const MAPS_API_KEY = 'AIzaSyAHf84f7w_OrzWnPx0VWRtMlx3oQy5mADM';

const STEP_MS = 250;
const BASE_STEP_SEC = 2;
const SAMPLE_SPACING_M = 40;
const SURVEY_VERSION = 'road_v2_reason_20261121';
const PROGRESS_KEY = 'road_survey_draft_v3_reason_20261121';
const LEGACY_PROGRESS_SUFFIX = '_road_survey_draft_v3_reason_20261121';
const LEGACY_SURVEY_VERSION_SUFFIX = '_road_v2_reason_20261121';
const RESEARCHER_MODE = /researcher\.html$/i.test(window.location.pathname);
const IS_SURVEY = !RESEARCHER_MODE;

function randomId(){
  const random = new Uint32Array(2);
  if(window.crypto?.getRandomValues){window.crypto.getRandomValues(random);}
  else{random[0]=Math.floor(Math.random()*4294967295);random[1]=Math.floor(Math.random()*4294967295);}
  return `P-${Array.from(random,x=>x.toString(16).padStart(8,'0')).join('').slice(0,12)}`;
}

// 道路経路が回答者ごとに変わった場合，集計時に検出できるよう指紋を保持する．
function routeSignature(path){
  if(!Array.isArray(path)||path.length<2)return '';
  const fractions=[0,.1,.2,.3,.4,.5,.6,.7,.8,.9,1];
  const cum=cumulativeDistances(path), total=cum[cum.length-1]||1;
  const values=fractions.map(f=>{
    const p=path[indexAtFraction(cum,f)];
    return `${Math.round(p.lat*500)},${Math.round(p.lng*500)}`;
  }).join('|')+'|'+Math.round(total/500);
  let hash=2166136261;
  for(let i=0;i<values.length;i++){
    hash^=values.charCodeAt(i);
    hash=Math.imul(hash,16777619);
  }
  return (hash>>>0).toString(16).padStart(8,'0');
}

const $ = id => document.getElementById(id);
const el = {
  status:$('status'),
  originInput:$('origin-input'),
  destinationInput:$('destination-input'),
  generate:$('generate-btn'),
  routeDistance:$('route-distance'),
  routeDuration:$('route-duration'),
  caseSelect:$('case-select'),
  caseNo:$('case-no'),
  participantTimeInfo:$('participant-time-info'),
  presentationPosition:$('presentation-position'),
  participantId:$('participant-id'),
  reshuffle:$('reshuffle-btn'),
  answeredCount:$('answered-count'),
  export:$('export-btn'),
  answerInputs:document.querySelectorAll('input[name="appropriateness"]'),
  reasonSelect:$('reason-select'),
  reasonOtherWrap:$('reason-other-wrap'),
  reasonOtherText:$('reason-other-text'),
  saveNext:$('save-next-btn'),
  unansweredNote:$('unanswered-note'),
  saveStatus:$('autosave-status'),
  exportHint:$('export-hint'),
  jumpMissing:$('jump-missing-btn'),
  clearProgress:$('clear-progress-btn'),
  introScreen:$('intro-screen'),
  introAck:$('intro-ack'),
  introNext:$('intro-next'),
  introResume:$('intro-resume'),
  introStatus:$('intro-status'),
  prev:$('prev-btn'),
  next:$('next-btn'),
  start:$('start-btn'),
  pause:$('pause-btn'),
  reset:$('reset-btn'),
  speed:$('speed-select'),
  preflight:$('preflight-btn'),
  preflightResult:$('preflight-result'),
  elapsed:$('elapsed'),
  aProgress:$('a-progress'),
};

let map;
let directionsService;
let directionsRenderer;
let originAutocomplete;
let destinationAutocomplete;

let baseRoute = [];
let baseCum = [];
let baseDurationSeconds = 0;
let baseDistanceMeters = 0;

let candidateCache = new Map();
let selectedCase = null;
let randomizedCases = [];
let orderSeed = 0;
let currentPresentationIndex = 0;
const answers = new Map();
const caseMetadata = new Map();
let expectedBaseSignature = '';
let routeContextInvalid = false;
let mapsReady = false;
let baseLoading = false;
let caseLoadToken = 0;
let preflightToken = 0;
let elapsedSeconds = 0;
let timer = null;

let aMarker = null;
let bMarker = null;
let candidateLine = null;

function setStatus(message, error=false){
  el.status.textContent = message;
  el.status.classList.toggle('error', error);
}

function latLngObject(point){
  if (typeof point.lat === 'function') return {lat:point.lat(), lng:point.lng()};
  return {lat:Number(point.lat), lng:Number(point.lng)};
}

function distanceMeters(a,b){
  return google.maps.geometry.spherical.computeDistanceBetween(
    new google.maps.LatLng(a.lat,a.lng),
    new google.maps.LatLng(b.lat,b.lng)
  );
}

function cumulativeDistances(route){
  const out=[0];
  for(let i=1;i<route.length;i++) out.push(out[i-1]+distanceMeters(route[i-1],route[i]));
  return out;
}

function indexAtFraction(cum,fraction){
  if(!cum.length) return 0;
  const total=cum[cum.length-1]||1;
  const target=total*Math.max(0,Math.min(1,Number(fraction)||0));
  let best=0, diff=Infinity;
  cum.forEach((v,i)=>{
    const d=Math.abs(v-target);
    if(d<diff){diff=d;best=i;}
  });
  return best;
}

function sampleRoute(path, spacing=SAMPLE_SPACING_M){
  const sampled=[latLngObject(path[0])];
  for(let i=1;i<path.length;i++){
    const a=path[i-1], b=path[i];
    const d=google.maps.geometry.spherical.computeDistanceBetween(a,b);
    const pieces=Math.max(1,Math.ceil(d/spacing));
    for(let j=1;j<=pieces;j++){
      sampled.push(latLngObject(
        google.maps.geometry.spherical.interpolate(a,b,j/pieces)
      ));
    }
  }
  return sampled;
}

function pointAtBaseFraction(f){
  return baseRoute[indexAtFraction(baseCum,f)];
}

function routeHeadingAtFraction(f){
  const center=indexAtFraction(baseCum,f);
  const i0=Math.max(0,center-4), i1=Math.min(baseRoute.length-1,center+4);
  if(i0===i1) return 0;
  return google.maps.geometry.spherical.computeHeading(
    new google.maps.LatLng(baseRoute[i0].lat,baseRoute[i0].lng),
    new google.maps.LatLng(baseRoute[i1].lat,baseRoute[i1].lng)
  );
}

function offsetPointMeters(point,meters,heading){
  return latLngObject(
    google.maps.geometry.spherical.computeOffset(
      new google.maps.LatLng(point.lat,point.lng),
      Math.max(0,Number(meters)||0),
      Number(heading)||0
    )
  );
}

function A(fraction){return {kind:'a',fraction};}
function C(fraction,distanceKm,heading){return {kind:'cardinal',fraction,distanceKm,heading};}
function N(fraction,distanceKm,side){return {kind:'normal',fraction,distanceKm,side};}

function resolvePlanNode(node){
  const f=Math.max(0,Math.min(1,Number(node.fraction)||0));
  const base=pointAtBaseFraction(f);
  if(node.kind==='a') return base;
  if(node.kind==='cardinal') return offsetPointMeters(base,Number(node.distanceKm||0)*1000,Number(node.heading||0));
  if(node.kind==='normal'){
    const heading=routeHeadingAtFraction(f);
    const side=Number(node.side||1)>=0?1:-1;
    return offsetPointMeters(base,Number(node.distanceKm||0)*1000,heading+side*90);
  }
  throw new Error('Unknown route node');
}

// 走行パターンごとに，現実的な出発地・目的地の組合せを複数用意する．
// 原則として経由地を強制せず，Google Mapsの通常の経路探索を尊重する．
// 各経路の分類は取得後の走行形状から検証する（後述）．
// 同一の走行パターンの2分先行・8分先行は，必ず同じ実道路経路を使用する．
// 出発地と目的地の通常経路を優先し，経由地は「複数区間共有」に限る．
// 形状と一致しない場合は勝手に別パターンへ再ラベルせず，理由を表示する．
const ROUTE_PATTERNS = [
  {key:'same_route',label:'自車Aと同一経路を同方向に走行',useBaseRoute:true,progress:0},
  {key:'merge_early',label:'経路前半で自車Aの経路へ合流',progress:0,referenceFraction:.55,
   plans:[[N(.10,1.5,1),A(1)],[N(.18,2.4,-1),A(1)],[N(.12,3.0,1),A(1)],
          [N(.10,1.2,-1),A(1)],[N(.26,3.4,-1),A(1)]]},
  {key:'merge_late',label:'経路後半で自車Aの経路へ合流',progress:0,referenceFraction:.87,
   plans:[[N(.72,1.6,1),A(1)],[N(.74,2.2,-1),A(1)],[N(.81,3.0,1),A(1)],
          [N(.67,2.9,-1),A(1)],[N(.83,1.4,-1),A(1)]]},
  {key:'leave_midway',label:'自車Aと経路共有後に途中で離脱',progress:0,referenceFraction:.35,
   plans:[[A(0),N(.67,2.0,1)],[A(0),N(.65,2.6,-1)],[A(0),N(.73,3.1,1)],
          [A(.08),N(.72,2.5,-1)],[A(0),N(.82,3.0,-1)]]},
  {key:'middle_only',label:'中間区間のみ自車Aと経路共有',progress:0,referenceFraction:.52,
   plans:[[N(.14,1.5,1),N(.80,1.5,-1)],[N(.14,2.0,-1),N(.82,2.0,1)],
          [N(.17,2.1,1),N(.85,1.4,-1)],[N(.12,1.3,-1),N(.83,1.7,1)]]},
  {key:'multi_shared',label:'複数の離れた区間で自車Aと経路共有',progress:0,referenceFraction:.62,
   // A路線上をある程度共有し，中盤の横道へ一度だけ寄り道してから再度A路線へ戻る．
   // 目的地を過ぎて戻るような順序の経由点は採用しない．
   plans:[[A(.06),A(.94),N(.47,.45,1)],[A(.06),A(.94),N(.51,.45,-1)],
          [A(.04),A(.91),N(.48,.65,1)],[A(.10),A(.94),N(.54,.65,-1)],
          [A(.08),A(.92),N(.42,.85,1)],[A(.05),A(.88),N(.52,.85,-1)],
          [A(.04),A(.96),N(.54,1.1,1)],[A(.07),A(.95),N(.48,1.1,-1)],
          [A(.12),A(.89),N(.47,1.4,1)],[A(.10),A(.93),N(.56,1.4,-1)]]},
  {key:'parallel_same_direction',label:'自車A近くの並行道路を同方向に走行',progress:0,referenceFraction:.55,
   plans:[[N(.06,2.2,1),N(.95,2.2,1)],[N(.05,2.2,-1),N(.94,2.2,-1)],
          [N(.05,2.8,1),N(.95,2.8,1)],[N(.05,2.8,-1),N(.95,2.8,-1)],
          [N(.13,3.3,1),N(.91,3.3,1)],[N(.13,3.3,-1),N(.91,3.3,-1)],
          [N(.09,1.1,1),N(.90,1.1,1)],[N(.09,1.1,-1),N(.90,1.1,-1)]]},
  {key:'parallel_opposite_direction',label:'自車A近くの並行道路を逆方向に走行',progress:0,referenceFraction:.55,
   plans:[[N(.95,2.2,1),N(.06,2.2,1)],[N(.94,2.2,-1),N(.05,2.2,-1)],
          [N(.95,2.8,1),N(.05,2.8,1)],[N(.95,2.8,-1),N(.05,2.8,-1)],
          [N(.91,3.3,1),N(.13,3.3,1)],[N(.91,3.3,-1),N(.13,3.3,-1)],
          [N(.90,1.1,1),N(.09,1.1,1)],[N(.90,1.1,-1),N(.09,1.1,-1)]]},
  {key:'single_crossing',label:'自車Aの経路と1回だけ交差',progress:0,referenceFraction:.52,
   // 同じA進捗付近の左右を結ぶ，現実にありうる横断道路を探索する．
   plans:[[N(.50,1.8,1),N(.50,1.8,-1)],[N(.50,1.8,-1),N(.50,1.8,1)],
          [N(.39,1.5,1),N(.45,1.5,-1)],[N(.60,1.5,-1),N(.63,1.5,1)],
          [N(.48,2.5,1),N(.54,2.5,-1)],[N(.48,2.5,-1),N(.54,2.5,1)],
          [N(.33,2.2,1),N(.39,2.2,-1)],[N(.69,2.0,-1),N(.65,2.0,1)],
          [N(.47,1.2,1),N(.47,1.2,-1)],[N(.47,1.2,-1),N(.47,1.2,1)]]},
  {key:'same_destination_different_route',firstVehicleNumber:21,label:'異なる経路から自車Aと同じ目的地へ向かう',progress:0,referenceFraction:.93,
   // 出発地点をA目的地の近く，かつ異なる方向に配置し，終盤の共有を抑える．
   plans:[[N(.91,3.0,1),A(1)],[N(.91,3.0,-1),A(1)],
          [N(.86,3.8,1),A(1)],[N(.86,3.8,-1),A(1)],
          [C(.97,3.0,0),A(1)],[C(.97,3.0,180),A(1)],
          [C(.96,3.5,90),A(1)],[C(.96,3.5,270),A(1)],
          [N(.80,4.6,1),A(1)],[N(.80,4.6,-1),A(1)]]},
  {key:'unrelated',firstVehicleNumber:23,label:'経路・目的地とも自車Aと無関係',progress:0,referenceFraction:.55,
   plans:[[N(.10,3.5,1),N(.85,3.5,1)],[N(.14,4.0,-1),N(.86,4.0,-1)],
          [N(.18,5.0,1),N(.78,5.0,1)],[N(.14,5.0,-1),N(.80,5.0,-1)]]},
];
const TIME_CONDITIONS = [
  {key:'lead2', label:'約2分先行', leadMinutes:2},
  {key:'lead8', label:'約8分先行', leadMinutes:8},
];

const CASES = [];
let caseNumber=1;
ROUTE_PATTERNS.forEach((pattern,patternIndex)=>{
  TIME_CONDITIONS.forEach((condition,timeIndex)=>{
    CASES.push({
      id:caseNumber++,
      // 元の研究者用対応表との整合を維持するため，19・20は欠番とする．
      code:String((pattern.firstVehicleNumber ?? (patternIndex*2+1)) + timeIndex).padStart(2,'0'),
      patternIndex,
      patternKey:pattern.key,
      patternLabel:pattern.label,
      conditionKey:condition.key,
      conditionLabel:condition.label,
      leadMinutes:condition.leadMinutes,
    });
  });
});

// 提示順を被験者ごとに再現できるよう，シード付きFisher-Yates法で22ケースを並べ替える．
function randomSeed(){
  if(window.crypto?.getRandomValues){
    const values=new Uint32Array(1);
    window.crypto.getRandomValues(values);
    return values[0]||1;
  }
  return Math.floor(Math.random()*4294967295)||1;
}
function seededRandom(seed){
  let state=seed>>>0;
  return ()=>{
    state=(state+0x6D2B79F5)>>>0;
    let t=state;
    t=Math.imul(t^(t>>>15),t|1);
    t^=t+Math.imul(t^(t>>>7),t|61);
    return ((t^(t>>>14))>>>0)/4294967296;
  };
}
function createRandomOrder(seed=null){
  orderSeed=(Number.isInteger(seed)&&seed>0)?seed:randomSeed();
  const rng=seededRandom(orderSeed);
  randomizedCases=CASES.slice();
  for(let i=randomizedCases.length-1;i>0;i--){
    const j=Math.floor(rng()*(i+1));
    [randomizedCases[i],randomizedCases[j]]=[randomizedCases[j],randomizedCases[i]];
  }
  currentPresentationIndex=0;
}
const REASON_CODES=new Set([
  'shared_route_long','shared_route_short','time_close','time_far',
  'different_direction','no_relevant_route','route_unclear','other'
]);
function hasCompleteAnswer(answer){
  if(!answer||!Number.isInteger(answer.appropriateness)||answer.appropriateness<1||answer.appropriateness>5)return false;
  if(!REASON_CODES.has(answer.reason))return false;
  if(answer.reason==='other'&&!String(answer.reasonOtherText||'').trim())return false;
  return true;
}
function completedCount(){
  return CASES.filter(c=>hasCompleteAnswer(answers.get(c.id))).length;
}
function missingCases(){
  return randomizedCases.filter(c=>!hasCompleteAnswer(answers.get(c.id)));
}
function updateAnsweredCount(){
  const count=completedCount();
  const missing=missingCases().map(c=>c.code);
  if(el.answeredCount)el.answeredCount.textContent=`${count} / ${CASES.length}`;
  if(el.unansweredNote)el.unansweredNote.textContent=count===CASES.length?'全ケース回答済み．CSVを保存してください．':`未完了：${missing.join('，')}`;
  if(el.export){
    el.export.disabled=!baseRoute.length||count!==CASES.length||caseMetadata.size!==CASES.length||routeContextInvalid;
    el.export.textContent=count===CASES.length?'回答結果CSVをダウンロード':`未完了 ${CASES.length-count} 件（Q1・Q2完了後に出力可能）`;
  }
  if(el.exportHint){el.exportHint.textContent=routeContextInvalid?'経路が以前の表示と異なるため，CSV出力を停止しています．調査担当者に連絡してください．':count===CASES.length?(caseMetadata.size===CASES.length?'22ケースすべて回答済みです．CSVをダウンロードし，調査担当者へ送ってください．':'以前の経路情報を確認できないケースがあります．各ケースを開いて再確認してください．'):`Q1・Q2未完了：${missing.join('，')}（合計${CASES.length-count}件）`}
  if(el.jumpMissing)el.jumpMissing.disabled=!baseRoute.length||!missing.length;
  if(el.saveNext)el.saveNext.disabled=!selectedCase||!hasCompleteAnswer(answers.get(selectedCase.id))||currentPresentationIndex>=randomizedCases.length-1;
}
function setSaveStatus(message, error=false){
  if(!el.saveStatus)return;
  el.saveStatus.textContent=message;
  el.saveStatus.style.background=error?'#fff0f0':'#eef6ff';
  el.saveStatus.style.color=error?'#b42318':'#165e93';
}
function saveProgress(){
  if(!IS_SURVEY)return;
  try{
    const data={
      version:3,
      surveyVersion:SURVEY_VERSION,
      participantId:el.participantId.value.trim(),
      orderSeed,
      currentPresentationIndex,
      baseOrigin:el.originInput.value.trim(),
      baseDestination:el.destinationInput.value.trim(),
      expectedBaseSignature,
      answers:Object.fromEntries([...answers].map(([id,a])=>[String(CASES.find(c=>c.id===id)?.code||''),a])),
      caseMetadata:Object.fromEntries(caseMetadata),
      savedAt:new Date().toISOString(),
    };
    window.localStorage.setItem(PROGRESS_KEY,JSON.stringify(data));
    setSaveStatus('このブラウザに自動保存済み．ページを閉じても同じブラウザで再開できます．');
  }catch(error){
    console.warn('Local storage save error',error);
    setSaveStatus('自動保存できませんでした．ブラウザの保存設定・空き容量を確認してください．',true);
  }
}
function findLegacyProgressKey(){
  for(let i=0;i<window.localStorage.length;i++){
    const key=window.localStorage.key(i);
    if(key?.endsWith(LEGACY_PROGRESS_SUFFIX))return key;
  }
  return null;
}
function restoreProgress(){
  if(!IS_SURVEY)return false;
  try{
    const savedKey=window.localStorage.getItem(PROGRESS_KEY)!==null?PROGRESS_KEY:findLegacyProgressKey();
    const saved=JSON.parse(savedKey?window.localStorage.getItem(savedKey)||'null':'null');
    const compatibleVersion=saved?.surveyVersion===SURVEY_VERSION||saved?.surveyVersion?.endsWith(LEGACY_SURVEY_VERSION_SUFFIX);
    if(!saved||saved.version!==3||!compatibleVersion)return false;
    if(!Number.isInteger(saved.orderSeed)||saved.orderSeed<1)return false;
    createRandomOrder(saved.orderSeed);
    el.participantId.value=typeof saved.participantId==='string'&&saved.participantId.trim()?saved.participantId:randomId();
    if(saved.baseOrigin==='東京学芸大学'&&saved.baseDestination==='東京都庁'){
      el.originInput.value=saved.baseOrigin;
      el.destinationInput.value=saved.baseDestination;
    }
    expectedBaseSignature=typeof saved.expectedBaseSignature==='string'?saved.expectedBaseSignature:'';
    for(const c of CASES){
      const a=saved.answers?.[c.code];
      if(a&&Number.isInteger(a.appropriateness)&&a.appropriateness>=1&&a.appropriateness<=5){
        answers.set(c.id,{
          appropriateness:a.appropriateness,
          reason:typeof a.reason==='string'?a.reason:'',
          reasonOtherText:typeof a.reasonOtherText==='string'?a.reasonOtherText.slice(0,300):'',
        });
      }
      const m=saved.caseMetadata?.[c.code];
      if(m&&typeof m.signature==='string'&&m.signature)caseMetadata.set(c.code,m);
    }
    currentPresentationIndex=Math.max(0,Math.min(CASES.length-1,Number(saved.currentPresentationIndex)||0));
    if(el.introResume)el.introResume.textContent=`以前の回答データを発見しました．回答済み ${completedCount()} / ${CASES.length} ケース．「次へ進む」で続きから再開できます．`;
    setSaveStatus(`自動保存データを復元しました（${completedCount()}/${CASES.length}件）．`);
    return true;
  }catch(error){
    console.warn('Local storage restore error',error);
    setSaveStatus('以前の保存データを読み込めませんでした．新しく開始します．',true);
    return false;
  }
}
function eraseProgress(){
  if(!window.confirm('保存済みの回答・提示順・匿名IDをすべて消去して最初から始めます．元に戻せません．よろしいですか？'))return;
  try{
    window.localStorage.removeItem(PROGRESS_KEY);
    const legacyKey=findLegacyProgressKey();
    if(legacyKey)window.localStorage.removeItem(legacyKey);
  }catch{}
  window.location.reload();
}
function syncOtherReasonUI(){
  if(!el.reasonOtherWrap||!el.reasonOtherText)return;
  const other=el.reasonSelect.value==='other';
  el.reasonOtherWrap.hidden=!other;
  el.reasonOtherText.disabled=!other||el.reasonSelect.disabled||routeContextInvalid;
  el.reasonOtherText.required=other;
}
function restoreAnswerSelection(){
  const answer=selectedCase?answers.get(selectedCase.id):null;
  el.answerInputs.forEach(input=>input.checked=Boolean(answer&&answer.appropriateness===Number(input.value)));
  el.reasonSelect.value=answer?.reason||'';
  el.reasonOtherText.value=answer?.reasonOtherText||'';
  syncOtherReasonUI();
  updateAnsweredCount();
}

function saveCurrentAnswer(field,value){
  if(!selectedCase||!selectedCase.candidate)return;
  const old=answers.get(selectedCase.id)||{};
  answers.set(selectedCase.id,{...old,[field]:value});
  updateAnsweredCount();
  saveProgress();
}

function resetRandomOrder(){
  if(completedCount()>0 && !window.confirm('回答済みの記録を消去して提示順を作り直しますか？ 保存が必要なら先にCSVを出力してください．')) return;
  ++caseLoadToken;
  stop();
  answers.clear();
  caseMetadata.clear();
  expectedBaseSignature='';
  routeContextInvalid=false;
  el.participantId.value=randomId();
  createRandomOrder();
  saveProgress();
  populateCases();
  updateAnsweredCount();
  if(baseRoute.length) selectCaseByIndex(0);
  else setStatus('ランダム提示順を作成しました．基準経路を生成してください．');
}
function quoteCsv(value){
  const raw=value==null?'':String(value);
  // 自由記述がExcelで数式として実行されないようにする．
  const s=/^[=+@\t\r]/.test(raw)?`'${raw}`:raw;
  return /[",\n\r]/.test(s)?`"${s.replace(/"/g,'""')}"`:s;
}
function exportSurveyCsv(){
  if(!randomizedCases.length || !baseRoute.length)return;
  const count=completedCount();
  if(routeContextInvalid){window.alert('保存済みの表示経路と現在の経路が異なるため，回答データを出力できません．調査担当者へ連絡してください．');return;}
  if(count!==CASES.length){
    window.alert(`未完了ケースが${CASES.length-count}件あります（車両：${missingCases().map(c=>c.code).join('，')}）．すべてのQ1・Q2を回答してからCSVを出力してください．`);
    return;
  }
  const unverified=CASES.filter(c=>!caseMetadata.has(c.code));
  if(unverified.length){window.alert(`経路確認が完了していないケースがあります：${unverified.map(c=>c.code).join('，')}．再度各ケースを開いてください．`);return;}
  const headers=[
    'survey_version','participant_id','order_seed','presentation_position','vehicle_id',
    'route_pattern_key','route_pattern','time_condition','lead_minutes',
    'appropriateness_rating','reason_code','reason_other_text',
    'base_origin','base_destination','base_distance_km','base_route_signature',
    'candidate_route_signature','candidate_route_distance_km','candidate_total_duration_sec',
    'candidate_initial_progress','departure_delay_sec','calibration_reference','case_status'
  ];
  const origin=el.originInput.value.trim(), destination=el.destinationInput.value.trim();
  const participant=el.participantId.value.trim()||randomId();
  if(!el.participantId.value.trim())el.participantId.value=participant;
  const rows=randomizedCases.map((c,i)=>{
    const a=answers.get(c.id)||{};
    return {
      survey_version:SURVEY_VERSION,
      participant_id:participant,
      order_seed:orderSeed,
      presentation_position:i+1,
      vehicle_id:c.code,
      route_pattern_key:c.patternKey,
      route_pattern:c.patternLabel,
      time_condition:c.conditionLabel,
      lead_minutes:c.leadMinutes,
      appropriateness_rating:a.appropriateness??'',
      reason_code:a.reason||'',
      reason_other_text:a.reason==='other'?String(a.reasonOtherText||'').trim():'',
      base_origin:origin,
      base_destination:destination,
      base_distance_km:baseDistanceMeters?(baseDistanceMeters/1000).toFixed(3):'',
      base_route_signature:routeSignature(baseRoute),
      candidate_route_signature:caseMetadata.get(c.code)?.signature||'',
      candidate_route_distance_km:caseMetadata.get(c.code)?.distanceKm||'',
      candidate_total_duration_sec:caseMetadata.get(c.code)?.durationSeconds||'',
      candidate_initial_progress:caseMetadata.get(c.code)?.initialProgress??'',
      departure_delay_sec:caseMetadata.get(c.code)?.departureDelaySeconds??'',
      calibration_reference:caseMetadata.get(c.code)?.referenceText||'',
      case_status:caseMetadata.has(c.code)?'ok':'not_visited'
    };
  });
  const csv='\uFEFF'+[headers.join(','),...rows.map(row=>headers.map(key=>quoteCsv(row[key])).join(','))].join('\r\n');
  const blob=new Blob([csv],{type:'text/csv;charset=utf-8;'});
  const url=URL.createObjectURL(blob);
  const a=document.createElement('a');
  const safeParticipant=participant.replace(/[^a-zA-Z0-9_-]/g,'_');
  a.href=url;
  a.download=`情報共有相手調査_回答結果_${safeParticipant}_${orderSeed}.csv`;
  document.body.appendChild(a);a.click();a.remove();
  window.setTimeout(()=>URL.revokeObjectURL(url),1000);
  setStatus(`回答CSVを出力しました（${count}/${CASES.length}ケース）．調査担当者へ提出してください．`);
  setSaveStatus('22ケースのCSVファイルを保存しました．調査担当者への送信を忘れずに行ってください．');
}

async function loadGoogleMaps(){
  await new Promise((resolve,reject)=>{
    window.initGroundTruthMap=resolve;
    const script=document.createElement('script');
    script.src=`https://maps.googleapis.com/maps/api/js?key=${encodeURIComponent(MAPS_API_KEY)}&libraries=geometry,places&callback=initGroundTruthMap`;
    script.async=true;
    script.defer=true;
    script.onerror=()=>reject(new Error('Google Maps APIの読み込みに失敗しました．'));
    document.head.appendChild(script);
  });
}

function initMap(){
  map=new google.maps.Map($('map'),{
    center:{lat:35.69,lng:139.48},
    zoom:12,
    streetViewControl:false,
    mapTypeControl:false,
  });
  directionsService=new google.maps.DirectionsService();
  directionsRenderer=new google.maps.DirectionsRenderer({
    map,
    suppressMarkers:true,
    polylineOptions:{strokeColor:'#1677ff',strokeOpacity:.75,strokeWeight:5,zIndex:20},
  });

  originAutocomplete=new google.maps.places.Autocomplete(el.originInput,{fields:['geometry','name','formatted_address']});
  destinationAutocomplete=new google.maps.places.Autocomplete(el.destinationInput,{fields:['geometry','name','formatted_address']});

  const legend=document.createElement('div');
  legend.className='map-legend';
  legend.innerHTML='<span><i class="dot a"></i>自車A</span><span><i class="dot b"></i>候補車 B</span>';
  map.controls[google.maps.ControlPosition.TOP_RIGHT].push(legend);
}

function directionsPromise(request){
  return new Promise((resolve,reject)=>{
    directionsService.route(request,(result,status)=>{
      if(status!=='OK'||!result?.routes?.length){
        reject(new Error(`Directions API: ${status}`));
        return;
      }
      resolve(result);
    });
  });
}

async function generateBaseRoute(){
  if(baseLoading)return;
  baseLoading=true;
  // 回答データとランダム提示順は，基準経路の再取得でも保持する．
  ++caseLoadToken;
  if(!randomizedCases.length)createRandomOrder();
  stop();
  selectedCase=null;
  el.start.disabled=true;
  el.reset.disabled=true;
  el.reshuffle.disabled=true;
  clearCaseVisuals();
  candidateCache.clear();
  CASES.forEach(c=>{
    delete c.candidate;delete c.durationSeconds;delete c.initialProgress;
    delete c.departureDelaySeconds;delete c.googleDurationSeconds;delete c.referenceText;delete c.failed;
  });
  ++preflightToken;
  if(el.preflight) el.preflight.disabled=true;
  if(el.preflightResult) el.preflightResult.textContent='経路生成後に診断できます．';
  updateAnsweredCount();
  const originText=el.originInput.value.trim();
  const destinationText=el.destinationInput.value.trim();
  if(!originText||!destinationText){
    setStatus('出発地と目的地を入力してください．',true);
    baseLoading=false;
    return;
  }

  try{
    setStatus('基準経路を取得しています…');
    el.generate.disabled=true;
    const originPlace=originAutocomplete?.getPlace();
    const destinationPlace=destinationAutocomplete?.getPlace();
    const result=await directionsPromise({
      origin:originPlace?.geometry?.location||originText,
      destination:destinationPlace?.geometry?.location||destinationText,
      travelMode:google.maps.TravelMode.DRIVING,
      provideRouteAlternatives:false,
    });
    directionsRenderer.setDirections(result);
    const routeObj=result.routes[0];
    const leg=routeObj.legs[0];
    baseRoute=sampleRoute(routeObj.overview_path);
    baseCum=cumulativeDistances(baseRoute);
    baseDistanceMeters=Number(leg.distance?.value)||baseCum[baseCum.length-1];
    baseDurationSeconds=Math.max(60,Number(leg.duration?.value)||1);
    const signature=routeSignature(baseRoute);
    if(expectedBaseSignature && expectedBaseSignature!==signature){
      routeContextInvalid=true;
      setStatus('以前の調査で使用した基準経路と異なる経路が取得されました．回答は保護されていますが，異なる経路が混ざるため回答とCSVの出力を停止しました．調査担当者に連絡してください．',true);
      el.originInput.readOnly=true;
      el.destinationInput.readOnly=true;
      updateAnsweredCount();
      return;
    }
    expectedBaseSignature=signature;

    el.routeDistance.textContent=`${(baseDistanceMeters/1000).toFixed(2)} km`;
    el.routeDuration.textContent=`${(baseDurationSeconds/60).toFixed(1)} 分`;

    if(baseDurationSeconds < 9*60){
      setStatus('基準経路を生成しました．8分先行条件を見せるため，所要時間10分以上の経路を推奨します．');
    }else{
      setStatus('基準経路を生成しました．評価ケースを選択できます．');
    }

    populateCases();
    if(el.preflight) el.preflight.disabled=false;
    const savedPosition=currentPresentationIndex;
    await selectCaseByIndex(savedPosition);
    saveProgress();
  }catch(error){
    console.error(error);
    setStatus(`経路生成失敗: ${error.message}`,true);
  }finally{
    el.generate.disabled=false;
    el.reshuffle.disabled=false;
    baseLoading=false;
  }
}

function populateCases(){
  if(!randomizedCases.length) createRandomOrder();
  el.caseSelect.innerHTML=randomizedCases.map((c,i)=>
    `<option value="${i}">提示${String(i+1).padStart(2,'0')}：車両${c.code}</option>`
  ).join('');
  el.caseSelect.disabled=!baseRoute.length;
  el.prev.disabled=!baseRoute.length;
  el.next.disabled=!baseRoute.length;
}

// 無理な迂回を防ぐ経路生成．
// Google Mapsの「通常の出発地→目的地」の経路を基本とし，
// 1経由地を必要とする一部の複雑な条件でも直行経路と比較する．
const MAX_DETOUR_RATIO = 1.30;
const MAX_DETOUR_EXTRA_KM = 2.0;
const MAX_SELF_RETURN_M = 130;
const MIN_LOOP_TRAVEL_M = 2200;
const PATH_PROXIMITY_M = 140;

function buildRequest(points, via=null){
  return {
    origin:points[0], destination:points[1],
    travelMode:google.maps.TravelMode.DRIVING,
    provideRouteAlternatives:!via, optimizeWaypoints:false,
    ...(via ? {waypoints:[{location:via,stopover:false}]} : {}),
  };
}

function routeLength(result){
  return (result.routes[0].legs||[]).reduce((sum,leg)=>sum+Number(leg.distance?.value||0),0);
}

function hasLargeLoop(points){
  // 街区を通るだけの近接は無視し，2.2km以上走って同じ地点に戻る経路を排除する．
  const cum=cumulativeDistances(points);
  const cellMeters=180;
  const metersPerLng=111320*Math.cos((points[0]?.lat||35.7)*Math.PI/180);
  const cells=new Map();
  for(let i=0;i<points.length;i+=3){
    const p=points[i];
    const gx=Math.floor(p.lng*metersPerLng/cellMeters);
    const gy=Math.floor(p.lat*111320/cellMeters);
    for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++){
      const prior=cells.get(`${gx+dx}:${gy+dy}`)||[];
      for(const j of prior){
        if(cum[i]-cum[j]>MIN_LOOP_TRAVEL_M && distanceMeters(points[i],points[j])<MAX_SELF_RETURN_M) return true;
      }
    }
    const key=`${gx}:${gy}`;
    if(!cells.has(key))cells.set(key,[]);
    cells.get(key).push(i);
  }
  return false;
}

function buildReferenceSpatialIndex(){
  const cellMeters=160;
  const metersPerLng=111320*Math.cos((baseRoute[0]?.lat||35.7)*Math.PI/180);
  const grid=new Map();
  const cellOf=p=>[Math.floor(p.lng*metersPerLng/cellMeters),Math.floor(p.lat*111320/cellMeters)];
  for(let i=0;i<baseRoute.length;i+=2){
    const [x,y]=cellOf(baseRoute[i]);const key=`${x}:${y}`;
    if(!grid.has(key))grid.set(key,[]);
    grid.get(key).push(i);
  }
  return {grid,cellOf};
}

function routeRelationStats(candidate){
  const index=buildReferenceSpatialIndex();
  const totalA=baseCum[baseCum.length-1]||1;
  const cum=cumulativeDistances(candidate);
  const flags=[];
  const crossings=[];
  const close=[];
  let nearCount=0;
  for(let i=0;i<candidate.length;i+=2){
    const [x,y]=index.cellOf(candidate[i]);
    let nearest=null, best=Infinity;
    for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++){
      for(const ai of index.grid.get(`${x+dx}:${y+dy}`)||[]){
        const d=distanceMeters(candidate[i],baseRoute[ai]);
        if(d<best){best=d;nearest=ai;}
      }
    }
    const isNear=nearest!==null&&best<=PATH_PROXIMITY_M;
    const bi=Math.min(candidate.length-1,i+4);
    const ai=Math.min(baseRoute.length-1,(nearest||0)+5);
    const bi0=Math.max(0,i-4), ai0=Math.max(0,(nearest||0)-5);
    const bVec=[candidate[bi].lng-candidate[bi0].lng,candidate[bi].lat-candidate[bi0].lat];
    const aVec=[baseRoute[ai].lng-baseRoute[ai0].lng,baseRoute[ai].lat-baseRoute[ai0].lat];
    const denom=Math.hypot(...bVec)*Math.hypot(...aVec)||1;
    const sameDirection=(bVec[0]*aVec[0]+bVec[1]*aVec[1])/denom>.50;
    // Aの進行方向に対するBの左右関係．符号反転は横断（交差）の根拠となる．
    let signedSide=null;
    if(nearest!==null){
      const px=111320*Math.cos(candidate[i].lat*Math.PI/180);
      const adx=aVec[0]*px, ady=aVec[1]*111320;
      const rx=(candidate[i].lng-baseRoute[nearest].lng)*px;
      const ry=(candidate[i].lat-baseRoute[nearest].lat)*111320;
      signedSide=(adx*ry-ady*rx)/(Math.hypot(adx,ady)||1);
    }
    flags.push({dist:best,close:isNear,sameDirection,signedSide,bi:i,frac:nearest===null?null:baseCum[nearest]/totalA});
    if(isNear) nearCount++;
  }
  // 「近接」の連続区間から，共有走行（最低約300m）と単純交差を分ける．
  const runs=[];
  let current=[];
  const finalize=()=>{if(current.length){runs.push(current);current=[];}};
  for(const point of flags){
    if(point.close){current.push(point);} else finalize();
  }
  finalize();
  const shared=[];
  const touching=[];
  for(const run of runs){
    const distance=(cum[run[run.length-1].bi]-cum[run[0].bi]) + 80;
    const dir=run.filter(x=>x.sameDirection).length/Math.max(1,run.length);
    const range=run.map(x=>x.frac).filter(x=>x!=null);
    const sides=run.map(x=>x.signedSide).filter(Number.isFinite);
    const crossing=sides.length>0&&Math.min(...sides)<-30&&Math.max(...sides)>30;
    const piece={distance,dir,crossing,first:Math.min(...range),last:Math.max(...range),biStart:run[0].bi,biEnd:run[run.length-1].bi};
    if(distance>=380 && dir>=.62) shared.push(piece);
    else touching.push(piece);
  }
  const longSharedM=shared.reduce((v,r)=>v+r.distance,0);
  const avgFraction=flags.filter(f=>f.close&&f.frac!=null).map(f=>f.frac);
  return {shared,touching,longSharedM,nearCount,flags,baseDistance:totalA,
    minFraction:avgFraction.length?Math.min(...avgFraction):null,
    maxFraction:avgFraction.length?Math.max(...avgFraction):null};
}

// Google Mapsの路線が，研究者の意図する「走行関係」を大まかに満たすかを確認する．
// 厳しすぎる100m以下の接触点数ではなく，実際の共有走行区間と進行方向を見る．
function routeMatchesPattern(pattern, candidateRoute){
  if(pattern.useBaseRoute) return true;
  const s=routeRelationStats(candidateRoute);
  const shared=s.shared.filter(r=>r.distance>=380);
  const shareKm=s.longSharedM/1000;
  const baseKm=s.baseDistance/1000;
  const start=shared.length?Math.min(...shared.map(r=>r.first)):1;
  const end=shared.length?Math.max(...shared.map(r=>r.last)):0;
  const key=pattern.key;
  const a0=baseRoute[0], a1=baseRoute[baseRoute.length-1];
  const b0=candidateRoute[0], b1=candidateRoute[candidateRoute.length-1];
  const meterLng=111320*Math.cos(a0.lat*Math.PI/180);
  const av=[(a1.lng-a0.lng)*meterLng,(a1.lat-a0.lat)*111320];
  const bv=[(b1.lng-b0.lng)*meterLng,(b1.lat-b0.lat)*111320];
  const alignment=(av[0]*bv[0]+av[1]*bv[1])/((Math.hypot(...av)*Math.hypot(...bv))||1);
  const minShare=Math.max(.3,Math.min(.75,baseKm*.04));
  const separatedShared=shared.some((a,i)=>shared.slice(i+1).some(b=>{
    if(b.first-a.last<.07 || b.biStart<=a.biEnd) return false;
    return s.flags.some(f=>f.bi>a.biEnd&&f.bi<b.biStart&&f.dist>240);
  }));
  // 横断角度が浅い場合，一時的にAと同方向と判定されることがある．
  // 左右反転を伴う短い近接区間も「交差」として数え，長い実共有区間とは区別する．
  const crossings=[...s.touching.filter(t=>t.crossing),
    ...shared.filter(t=>t.crossing&&t.distance<=600)].sort((a,b)=>a.biStart-b.biStart);
  const trueShareKm=s.shared.filter(t=>!(t.crossing&&t.distance<=600))
    .reduce((sum,t)=>sum+t.distance,0)/1000;

  if(key==='merge_early')return shareKm>=minShare && start<.52 && end>.73;
  if(key==='merge_late')return shareKm>=Math.min(.45,baseKm*.03)&&start>.48&&end>.83;
  if(key==='leave_midway')return shareKm>=minShare&&start<.22&&end<.89;
  if(key==='middle_only')return shareKm>=minShare&&start>.13&&end<.90;
  if(key==='multi_shared')return separatedShared;

  // 多少の道路重複は都市部で避けられないが，主要部分は並行別経路とする．
  if(key==='parallel_same_direction')return shareKm<Math.min(2.2,baseKm*.12)&&s.nearCount/s.flags.length<.18&&alignment>.60;
  if(key==='parallel_opposite_direction')return shareKm<Math.min(2.2,baseKm*.12)&&s.nearCount/s.flags.length<.18&&alignment<-.60;
  // 交差は共有区間がほとんどないことを必要とし，近接の短いイベント数で判定する．
  if(key==='single_crossing')return trueShareKm<.60 && crossings.length===1;
  if(key==='same_destination_different_route')return shareKm<Math.min(4,baseKm*.18)&&distanceMeters(b1,a1)<230;
  if(key==='unrelated')return shareKm<.40&&crossings.length<=1&&distanceMeters(b1,a1)>1200;
  return false;
}
async function requestCandidateRoute(pattern){
  if(pattern.useBaseRoute){
    return {route:baseRoute.map(p=>({...p})),distanceMeters:baseCum[baseCum.length-1],durationSeconds:baseDurationSeconds};
  }

  const failed=[];
  for(let planNumber=0;planNumber<(pattern.plans||[]).length;planNumber++){
    const plan=pattern.plans[planNumber];
    const points=plan.map(resolvePlanNode);
    const ends=[points[0],points[1]];
    const via=points.length>2?points[2]:null;
    try{
      const direct=await directionsPromise(buildRequest(ends));
      const shortestDirectMeters=Math.min(...(direct.routes||[]).map(r=>routeLength({routes:[r]})));
      const result=via?await directionsPromise(buildRequest(ends,via)):direct;
      let failure='';
      // Google Mapsの複数の通常経路を比較し，ループのない現実的な経路を採用する．
      const options=(result.routes||[]).slice().sort(
        (a,b)=>(a.legs||[]).reduce((s,l)=>s+Number(l.duration?.value||0),0)
              -(b.legs||[]).reduce((s,l)=>s+Number(l.duration?.value||0),0)
      );
      for(const apiRoute of options){
        const roadResult={routes:[apiRoute]};
        const traveled=routeLength(roadResult);
        const directLength=shortestDirectMeters;
        if(!traveled||!directLength){failure='距離なし';continue;}
        const straightLineMeters=distanceMeters(ends[0],ends[1]);
        if(straightLineMeters>800 && directLength/straightLineMeters>2.3 &&
           directLength-straightLineMeters>3000){
          failure='出発地・目的地間の距離が長すぎる';continue;
        }
        const detourKm=(traveled-directLength)/1000;
        if(traveled/directLength>MAX_DETOUR_RATIO && detourKm>MAX_DETOUR_EXTRA_KM){
          failure=`${(traveled/directLength).toFixed(2)}倍の迂回`;continue;
        }
        const road=routeResult(roadResult);
        if(hasLargeLoop(road.route)){failure='ループ';continue;}
        if(!routeMatchesPattern(pattern,road.route)){failure='経路関係不一致';continue;}
        console.info(`候補車パターン ${pattern.key}: 設計案${planNumber+1}採用`,
          {routeDistanceKm:(traveled/1000).toFixed(2),directDistanceKm:(directLength/1000).toFixed(2)});
        return {...road,validated:true,planNumber:planNumber+1,
          detourRatio:Math.round(100*traveled/directLength)/100};
      }
      failed.push(`案${planNumber+1}: ${failure||'候補なし'}`);
    }catch(error){failed.push(`案${planNumber+1}: ${error.message}`);}
  }
  const reasons=failed.slice(-8).join('，');
  throw new Error(`「${pattern.label}」の自然な経路が見つかりませんでした．試行${failed.length}案．${reasons}`);
}
function routeResult(result){
  const r=result.routes[0];
  const legs=r.legs||[];
  return {
    route:sampleRoute(r.overview_path),
    distanceMeters:legs.reduce((s,l)=>s+Number(l.distance?.value||0),0),
    durationSeconds:Math.max(60,legs.reduce((s,l)=>s+Number(l.duration?.value||0),0)),
  };
}

function findClosestIndex(route, target){
  let best=0, bestDist=Infinity;
  route.forEach((p,i)=>{
    const d=distanceMeters(p,target);
    if(d<bestDist){bestDist=d;best=i;}
  });
  return {index:best,distance:bestDist};
}

function firstReferenceFraction(pattern){
  return Number(pattern.referenceFraction ?? (pattern.useBaseRoute ? .35 : .60));
}

function calibrateCandidateDuration(pattern, candidateRoute, candidateCum, leadMinutes, actualDurationSeconds){
  // 車両をGoogle Mapsの推定走行速度で動かす．ETA差を作るために
  // 不自然な高速走行をさせず，Bの初期位置または出発時刻を調整する．
  const f=firstReferenceFraction(pattern);
  const ai=indexAtFraction(baseCum,f);
  const refPoint=baseRoute[ai];
  const near=findClosestIndex(candidateRoute,refPoint);
  const bCumTotal=candidateCum[candidateCum.length-1]||1;
  const aCumTotal=baseCum[baseCum.length-1]||1;
  const aEtaToRef=baseDurationSeconds*(baseCum[ai]/aCumTotal);
  const targetBEta=aEtaToRef-leadMinutes*60;
  if(targetBEta<=60) {
    throw new Error('基準経路の所要時間が短く，指定の先行時間差を設定できません');
  }
  // 同じ道路を通過しないパターンでは，Bの進捗率60%地点を代表比較点とする．
  // この場合「共通CPへのETA差」ではないことに注意．
  const refBFrac=near.distance<300?candidateCum[near.index]/bCumTotal:Math.min(.95,f);
  const googleDuration=Math.max(60,actualDurationSeconds);
  const fromStartBETA=googleDuration*refBFrac;
  let initialProgress=0;
  let departureDelaySeconds=0;
  if(fromStartBETA>=targetBEta){
    initialProgress=Math.max(0,Math.min(refBFrac,refBFrac-targetBEta/googleDuration));
  }else{
    departureDelaySeconds=targetBEta-fromStartBETA;
  }
  return {
    durationSeconds:departureDelaySeconds+googleDuration*(1-initialProgress),
    googleDurationSeconds:googleDuration,
    initialProgress,
    departureDelaySeconds,
    referenceText:near.distance<300?'共通地点への到達時刻差':'比較用の走行進捗時刻差',
    anchorDistance:near.distance,
  };
}

async function ensureCandidatePattern(patternIndex){
  if(candidateCache.has(patternIndex)) return candidateCache.get(patternIndex);
  const pattern=ROUTE_PATTERNS[patternIndex];
  const pending=requestCandidateRoute(pattern).then(road=>({
    ...road,
    cum:cumulativeDistances(road.route),
  })).catch(error=>{
    candidateCache.delete(patternIndex);
    throw error;
  });
  candidateCache.set(patternIndex,pending);
  return pending;
}


// 研究者が本調査前に22ケースを一括検証するための診断機能．
// 2分・8分は同じ経路を共有するため，道路経路の取得は11パターンのみ．
async function preflightAllCases(){
  if(!baseRoute.length || !el.preflight) return;
  const token=++preflightToken;
  el.preflight.disabled=true;
  const messages=[];
  let passed=0;
  for(let i=0;i<ROUTE_PATTERNS.length;i++){
    if(token!==preflightToken) return;
    const ids=CASES.filter(c=>c.patternIndex===i).map(c=>c.code);
    const label=ids.join('／');
    el.preflightResult.textContent=`検証中：${i+1}/${ROUTE_PATTERNS.length}パターン…`;
    try{
      const candidate=await ensureCandidatePattern(i);
      for(const time of TIME_CONDITIONS){
        calibrateCandidateDuration(ROUTE_PATTERNS[i],candidate.route,candidate.cum,time.leadMinutes,candidate.durationSeconds);
      }
      passed++;
      messages.push(`${label}：OK（経路案 ${candidate.planNumber||1}）`);
    }catch(error){
      messages.push(`${label}：失敗 — ${error.message}`);
    }
    el.preflightResult.textContent=`道路パターン検証 ${i+1}/${ROUTE_PATTERNS.length}，成功 ${passed}/${i+1}\n${messages.join('\n')}`;
    await new Promise(resolve=>window.setTimeout(resolve,350));
  }
  if(token!==preflightToken) return;
  el.preflight.disabled=false;
  el.preflightResult.textContent=`事前診断結果：${passed}/${ROUTE_PATTERNS.length}パターン成功（計${passed*TIME_CONDITIONS.length}/${CASES.length}ケース）\n${messages.join('\n')}`;
  setStatus(passed===ROUTE_PATTERNS.length?'全11パターンの経路条件チェックに成功しました．地図上での目視確認も行ってください．':
    `${ROUTE_PATTERNS.length-passed}パターンが未生成です．研究者用の事前診断欄で原因を確認してください．`,passed!==ROUTE_PATTERNS.length);
}

async function selectCaseByIndex(index){
  if(!baseRoute.length) return;
  const token=++caseLoadToken;
  stop();
  index=Math.max(0,Math.min(randomizedCases.length-1,Number(index)||0));
  currentPresentationIndex=index;
  saveProgress();
  el.caseSelect.value=String(index);
  const c=randomizedCases[index];
  selectedCase=c;
  elapsedSeconds=0;
  el.presentationPosition.textContent=`提示 ${index+1} / ${randomizedCases.length}`;
  el.caseNo.textContent=c.code;
  el.participantTimeInfo.textContent='候補車Bの経路を準備しています…';
  el.start.disabled=true;
  el.reset.disabled=true;
  clearCaseVisuals();
  el.answerInputs.forEach(input=>input.disabled=true);
  el.reasonOtherText.disabled=true;
  el.reasonSelect.disabled=true;
  restoreAnswerSelection();

  try{
    setStatus(`提示 ${index+1}/${randomizedCases.length}：候補車経路を準備しています…`);
    const pattern=ROUTE_PATTERNS[c.patternIndex];
    const candidate=await ensureCandidatePattern(c.patternIndex);
    if(token!==caseLoadToken) return;
    const timing=calibrateCandidateDuration(pattern,candidate.route,candidate.cum,c.leadMinutes,candidate.durationSeconds);
    c.candidate=candidate;
    c.durationSeconds=timing.durationSeconds;
    c.initialProgress=timing.initialProgress;
    c.departureDelaySeconds=timing.departureDelaySeconds;
    c.googleDurationSeconds=timing.googleDurationSeconds;
    c.referenceText=timing.referenceText;
    c.failed=false;
    const signature=routeSignature(candidate.route);
    const prior=caseMetadata.get(c.code);
    if(prior?.signature && prior.signature!==signature){
      routeContextInvalid=true;
      updateAnsweredCount();
      setStatus(`車両${c.code}の道路経路が前回の回答時と変わりました．回答の混在を避けるため調査担当者に連絡してください．`,true);
      el.participantTimeInfo.textContent='経路が前回の回答時と異なるため，回答を停止しました．';
      return;
    }
    caseMetadata.set(c.code,{
      signature,
      distanceKm:candidate.distanceMeters?(candidate.distanceMeters/1000).toFixed(3):'',
      durationSeconds:c.durationSeconds||'',
      initialProgress:c.initialProgress==null?'':c.initialProgress.toFixed(5),
      departureDelaySeconds:c.departureDelaySeconds==null?'':c.departureDelaySeconds.toFixed(1),
      referenceText:c.referenceText||''
    });
    saveProgress();

    el.participantTimeInfo.textContent='青が自車A，橙が候補車Bです．それぞれの走行経路と動きを確認してください．';
    drawSelectedCase();
    resetCase();
    el.start.disabled=false;
    el.reset.disabled=false;
    el.answerInputs.forEach(input=>input.disabled=routeContextInvalid);
    el.reasonSelect.disabled=routeContextInvalid;
    syncOtherReasonUI();
    setStatus(`提示 ${index+1}/${randomizedCases.length}・車両${c.code} を表示中です．`);
  }catch(error){
    if(token!==caseLoadToken) return;
    console.error(error);
    c.failed=true;
    setStatus(`候補車${c.code}の経路生成失敗：${error.message}`,true);
    el.participantTimeInfo.textContent='このケースは道路経路の品質条件を満たさないため回答できません．詳しい原因は上の状態欄に表示しています．';
  }
}

function clearCaseVisuals(){
  if(aMarker){aMarker.setMap(null);aMarker=null;}
  if(bMarker){bMarker.setMap(null);bMarker=null;}
  if(candidateLine){candidateLine.setMap(null);candidateLine=null;}
}

function markerIcon(color,label){
  return {
    path:google.maps.SymbolPath.CIRCLE,
    scale:11,
    fillColor:color,
    fillOpacity:1,
    strokeColor:'#ffffff',
    strokeWeight:2,
    labelOrigin:new google.maps.Point(0,0),
  };
}

function drawSelectedCase(){
  clearCaseVisuals();
  if(!selectedCase?.candidate) return;
  const routeB=selectedCase.candidate.route;

  candidateLine=new google.maps.Polyline({
    path:routeB,map,strokeColor:'#f97316',strokeOpacity:.72,strokeWeight:5,zIndex:19,
  });

  aMarker=new google.maps.Marker({
    position:baseRoute[0],map,title:'自車A',
    label:{text:'A',color:'#fff',fontWeight:'700'},
    icon:markerIcon('#1677ff','A'),zIndex:100,
  });
  bMarker=new google.maps.Marker({
    position:routeB[0],map,title:'候補車 B',
    label:{text:'B',color:'#fff',fontWeight:'700'},
    icon:markerIcon('#f97316','B'),zIndex:101,
  });

  const bounds=new google.maps.LatLngBounds();
  baseRoute.forEach(p=>bounds.extend(p));
  routeB.forEach(p=>bounds.extend(p));
  map.fitBounds(bounds,48);
}

function pointAtElapsed(route,cum,duration,elapsed){
  const f=Math.max(0,Math.min(1,elapsed/Math.max(1,duration)));
  const idx=indexAtFraction(cum,f);
  return {point:route[idx],fraction:f};
}

function renderMotion(){
  if(!selectedCase?.candidate) return;
  const a=pointAtElapsed(baseRoute,baseCum,baseDurationSeconds,elapsedSeconds);
  const bElapsed=Math.max(0,elapsedSeconds-(selectedCase.departureDelaySeconds||0));
  const bF=Math.max(0,Math.min(1,(selectedCase.initialProgress||0)+bElapsed/Math.max(1,selectedCase.googleDurationSeconds)));
  const bI=indexAtFraction(selectedCase.candidate.cum,bF);
  const b={point:selectedCase.candidate.route[bI],fraction:bF};

  aMarker?.setPosition(a.point);
  bMarker?.setPosition(b.point);
  el.elapsed.textContent=formatTime(elapsedSeconds);
  el.aProgress.textContent=`${(a.fraction*100).toFixed(1)}%`;

  const maxDuration=Math.max(baseDurationSeconds,selectedCase.durationSeconds);
  if(elapsedSeconds>=maxDuration){
    stop();
    setStatus(`評価番号 ${selectedCase.code} の再生が終了しました．`);
  }
}

function formatTime(sec){
  const s=Math.max(0,Math.round(sec));
  return `${Math.floor(s/60)}:${String(s%60).padStart(2,'0')}`;
}

function start(){
  if(!selectedCase?.candidate||timer) return;
  timer=window.setInterval(()=>{
    const speed=Math.max(1,Number(el.speed.value)||1);
    const maxDuration=Math.max(baseDurationSeconds,selectedCase.durationSeconds);
    elapsedSeconds=Math.min(maxDuration,elapsedSeconds+BASE_STEP_SEC*speed);
    renderMotion();
  },STEP_MS);
  el.start.disabled=true;
  el.pause.disabled=false;
  setStatus(`評価番号 ${selectedCase.code} を再生中です．`);
}

function stop(){
  if(timer) window.clearInterval(timer);
  timer=null;
  el.pause.disabled=true;
  if(selectedCase?.candidate) el.start.disabled=false;
}

function resetCase(){
  stop();
  elapsedSeconds=0;
  renderMotion();
}

function changeCase(delta){
  if(el.caseSelect.disabled) return;
  const current=Number(el.caseSelect.value)||0;
  const next=Math.max(0,Math.min(randomizedCases.length-1,current+delta));
  selectCaseByIndex(next);
}

function setupIntro(){
  if(!IS_SURVEY)return;
  if(!el.introScreen||!el.introAck||!el.introNext)return;
  el.introAck.addEventListener('change',()=>{
    el.introNext.disabled=!el.introAck.checked;
  });
  el.introNext.addEventListener('click',async()=>{
    if(!el.introAck.checked)return;
    el.introNext.disabled=true;
    el.introStatus.textContent=mapsReady?'シミュレータを表示します…':'Google Mapsを読み込んでいます…';
    try{
      if(!mapsReady){
        // mainによるGoogle Maps初期化が終わるまで確認画面のままにする．
        await new Promise((resolve,reject)=>{
          let checks=0;
          const wait=()=>{
            if(mapsReady){resolve();return;}
            if(++checks>300){reject(new Error('地図の初期化に失敗しました．ページを更新してください．'));return;}
            window.setTimeout(wait,100);
          };
          wait();
        });
      }
      el.introScreen.hidden=true;
      document.body.classList.remove('survey-intro');
      document.body.style.overflow='';
      if(!map)initMap();
      window.setTimeout(()=>{
        if(map){google.maps.event.trigger(map,'resize');}
      },100);
      if(!baseRoute.length)await generateBaseRoute();
    }catch(error){
      el.introScreen.hidden=false;
      document.body.classList.add('survey-intro');
      el.introStatus.textContent=error.message;
      el.introNext.disabled=false;
    }
  });
}

async function main(){
  setupIntro();
  if(IS_SURVEY){
    if(!restoreProgress()){
      createRandomOrder();
      el.participantId.value=randomId();
      saveProgress();
    }
  }else{
    createRandomOrder();
    el.participantId.value=randomId();
  }
  try{
    await loadGoogleMaps();
    if(!IS_SURVEY)initMap();
    mapsReady=true;
    if(el.introStatus)el.introStatus.textContent='準備完了．内容を確認したら「次へ進む」を押してください．';
    populateCases();
    updateAnsweredCount();
    setStatus('準備完了．走行データを読み込んでください．');

    el.generate.addEventListener('click',generateBaseRoute);
    el.preflight?.addEventListener('click',preflightAllCases);
    el.caseSelect.addEventListener('change',()=>selectCaseByIndex(Number(el.caseSelect.value)));
    el.prev.addEventListener('click',()=>changeCase(-1));
    el.next.addEventListener('click',()=>changeCase(1));
    el.start.addEventListener('click',start);
    el.pause.addEventListener('click',stop);
    el.reset.addEventListener('click',resetCase);
    el.reshuffle.addEventListener('click',resetRandomOrder);
    el.export.addEventListener('click',exportSurveyCsv);
    el.jumpMissing?.addEventListener('click',()=>{
      const pending=missingCases()[0];
      if(pending)selectCaseByIndex(randomizedCases.findIndex(c=>c.id===pending.id));
    });
    el.clearProgress?.addEventListener('click',eraseProgress);
    el.answerInputs.forEach(input=>input.addEventListener('change',()=>{
      if(input.checked)saveCurrentAnswer('appropriateness',Number(input.value));
    }));
    el.reasonSelect.addEventListener('change',()=>{
      saveCurrentAnswer('reason',el.reasonSelect.value);
      syncOtherReasonUI();
    });
    el.reasonOtherText.addEventListener('input',()=>saveCurrentAnswer('reasonOtherText',el.reasonOtherText.value));
    el.saveNext.addEventListener('click',()=>{
      if(!hasCompleteAnswer(answers.get(selectedCase?.id)))return;
      changeCase(1);
    });
    if(IS_SURVEY){
      el.originInput.readOnly=true;
      el.destinationInput.readOnly=true;
      el.participantId.readOnly=true;
      const diag=document.getElementById('researcher-diagnostics');
      if(diag)diag.hidden=true;
      el.reshuffle.hidden=true;
      window.addEventListener('pagehide',saveProgress);
    }
  }catch(error){
    console.error(error);
    if(el.introStatus)el.introStatus.textContent='地図の読み込みに失敗しました：'+error.message;
    setStatus(error.message,true);
  }
}

main();
