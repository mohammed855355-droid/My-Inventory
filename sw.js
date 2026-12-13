// Keeps the app working without internet. Online it loads the latest copy; offline the saved one.
const CACHE='hw-inventory-shell-v1';
const FILES=['./','index.html','manifest.webmanifest','icon-180.png','icon-512.png'];
self.addEventListener('install',e=>e.waitUntil(caches.open(CACHE).then(c=>c.addAll(FILES)).then(()=>self.skipWaiting())));
self.addEventListener('activate',e=>e.waitUntil(self.clients.claim()));
self.addEventListener('fetch',e=>{
  const req=e.request,url=new URL(req.url);
  if(req.method!=='GET'||url.origin!==location.origin)return;
  const saved=()=>caches.match(req,{ignoreSearch:true}).then(r=>r||caches.match('index.html'));
  const fresh=fetch(req,{cache:'no-cache'}).then(res=>{
    if(!res.ok)throw new Error(res.status);
    const copy=res.clone();
    const store=caches.open(CACHE).then(c=>c.put(req,copy)).catch(()=>{});
    try{e.waitUntil(store);}catch{}
    return res;
  });
  const slow=new Promise((_,no)=>setTimeout(no,3000));
  e.respondWith(Promise.race([fresh,slow]).catch(()=>saved().then(r=>r||fresh)));
});
