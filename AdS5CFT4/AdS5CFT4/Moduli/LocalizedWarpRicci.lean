import AdS5CFT4.Moduli.LocalizedWarpGeometry
/-! The genuine radial and local round-sphere Ricci contractions
at the north chart origin. Every mixed angular derivative of the
warp contribution vanishes there because the sphere first jet is
zero; the angular second metric derivatives are the independently
computed graphSecond. No five-dimensional Ricci coefficient is
reused in ten dimensions. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Matrix Set Filter Ix
open scoped BigOperators Topology

def symbolsD {n:ℕ}(u f df ddf:ℝ):Ix n→Ix n→Ix n→ℝ
  | v,v,v=>ddf/2
  | r,v,v=>(df^2+f*ddf)/2
  | r,v,r|r,r,v=> -ddf/2
  | v,a i,a j=> -δ i j
  | r,a i,a j=> -(df*u+f)*δ i j
  | a i,r,a j|a i,a j,r=> -δ i j/u^2
  | _,_,_=>0
theorem actual_symbolD {n:ℕ}{F D:ℝ→ℝ}{u dd:ℝ}(up:0<u)
    (hf:HasDerivAt F (D u) u)(hd:HasDerivAt D dd u)(k a b:Ix n):
    HasDerivAt (fun t=>symbols t (F t) (D t) k a b) (symbolsD u (F u) (D u) dd k a b) u:=by
  have dF:HasDerivAt (fun t=>F t*D t/2) ((D u^2+F u*dd)/2) u:=by
    apply ((hf.mul hd).div_const 2).congr_deriv;ring
  have dm(i j:Fin n):HasDerivAt (fun t=> -F t*t*δ i j) (-(D u*u+F u)*δ i j) u:=by
    apply ((hf.neg.mul (hasDerivAt_id u)).mul_const (δ i j)).congr_deriv
    simp only [id_eq,Pi.neg_apply];ring
  have di(i j:Fin n):HasDerivAt (fun t:ℝ=>δ i j/t) (-δ i j/u^2) u:=by
    apply ((hasDerivAt_const u (δ i j)).div (hasDerivAt_id u) up.ne').congr_deriv
    simp
  cases k<;>cases a<;>cases b<;>simp only [symbols,symbolsD]
  all_goals first
    | exact (hasDerivAt_const _ _)
    | exact hd.div_const 2
    | exact hd.neg.div_const 2
    | exact dF
    | exact dm _ _
    | exact di _ _
    | skip
  apply (((hasDerivAt_id u).neg).mul_const _).congr_deriv
  ring

theorem actual_radial_connection_deriv {n:ℕ}{F D:ℝ→ℝ}{u dd:ℝ}(up:0<u)
    (hf:∀t>0,HasDerivAt F (D t) t)(hd:HasDerivAt D dd u)(k a b:Ix n):
    deriv (fun t=>radialConnection F t k a b) u=symbolsD u (F u) (D u) dd k a b:=by
  have eq:(fun t=>radialConnection F t k a b)=ᶠ[𝓝 u] (fun t=>symbols t (F t) (D t) k a b):=by
    filter_upwards [eventually_gt_nhds up] with t ht
    exact actual_radial_connection ht (hf t ht) k a b
  rw [eq.deriv_eq,(actual_symbolD up (hf u up) hd k a b).deriv]
def radialRicci {n:ℕ}(F:ℝ→ℝ)(u:ℝ)(a b:Ix n):ℝ:=sumIx (fun k=>
  partialR k (fun t=>radialConnection F t k a b) u-
  partialR b (fun t=>radialConnection F t k a k) u+
  sumIx (fun l=>radialConnection F u k k l*radialConnection F u l a b-
      radialConnection F u k b l*radialConnection F u l a k))
def radialRicciComponents {n:ℕ}(u f df dd:ℝ):Ix n→Ix n→ℝ
  | v,v=>f*(dd+(n:ℝ)*df/u)/2
  | r,v|v,r=> -(dd+(n:ℝ)*df/u)/2
  | a i,a j=> -(u*df+((n:ℝ)-1)*f)*δ i j
  | _,_=>0
theorem actual_radial_ricci {n:ℕ}{F D:ℝ→ℝ}{u dd:ℝ}(up:0<u)
    (hf:∀t>0,HasDerivAt F (D t) t)(hd:HasDerivAt D dd u)(a b:Ix n):
    radialRicci F u a b=radialRicciComponents u (F u) (D u) dd a b:=by
  unfold radialRicci partialR
  simp only [actual_radial_connection_deriv up hf hd,actual_radial_connection up (hf u up)]
  cases a<;>cases b<;>simp [sumIx,radialRicciComponents,symbols,symbolsD,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [up.ne'] <;>ring

def fullAngularJet {n:ℕ}(u:ℝ)(y:Ang n)(k i j:Ix n):ℝ:=match k,i,j with
  | a l,a i,a j=>u^2*graphJet y l i j
  | _,_,_=>0
def angularSecond {n:ℕ}(u:ℝ)(k l i j:Ix n):ℝ:=match k,l,i,j with
  | a k,a l,a i,a j=>u^2*graphSecond l k i j
  | _,_,_,_=>0
theorem actual_angularSecond {n:ℕ}(u:ℝ)(k:Fin n)(l i j:Ix n):
    HasDerivAt (fun t=>fullAngularJet u (ypath (0:Ang n) k t) l i j) (angularSecond u (a k) l i j) 0:=by
  cases l<;>cases i<;>cases j<;>simp only [fullAngularJet,angularSecond]
  all_goals first
    | exact (hasDerivAt_const _ _)
    | exact (graphSecond_actual _ _ _ _).const_mul _
/-- At angular first jet zero the inverse derivative contribution is
zero. The angular derivative of Γ is exactly inverse times the
actual angular second jets. -/
def angularGammaD {n:ℕ}(u f:ℝ)(l k a b:Ix n):ℝ:=
  sumIx (fun p=>inverse u f k p/2*(
    angularSecond u l a p b+angularSecond u l b p a-angularSecond u l p a b))
def intrinsicGammaD {n:ℕ}(l k a b:Ix n):ℝ:=match l,k,a,b with
  | Ix.a l,Ix.a k,Ix.a i,Ix.a j=>(graphSecond l i k j+graphSecond l j k i-graphSecond l k i j)/2
  | _,_,_,_=>0
theorem angularGamma_exact {n:ℕ}{u:ℝ}(up:0<u)(f:ℝ)(l k a b:Ix n):
    angularGammaD u f l k a b=intrinsicGammaD l k a b:=by
  unfold angularGammaD
  cases l<;>cases k<;>cases a<;>cases b<;>
    simp [angularSecond,intrinsicGammaD,inverse,sumIx,δ,ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try field_simp [up.ne']
  all_goals simp only [graphSecond] <;>ring
def angularRicci {n:ℕ}(u f:ℝ)(a b:Ix n):ℝ:=
  sumIx (fun k=>angularGammaD u f k k a b-angularGammaD u f b k a k)
def angularRicciComponents {n:ℕ}:Ix n→Ix n→ℝ
  | a i,a j=>((n:ℝ)-1)*δ i j
  | _,_=>0
theorem angular_ricci_actual {n:ℕ}{u:ℝ}(up:0<u)(f:ℝ)(a b:Ix n):
    angularRicci u f a b=angularRicciComponents a b:=by
  unfold angularRicci
  simp only [angularGamma_exact up]
  cases a<;>cases b<;>simp [sumIx,intrinsicGammaD,angularRicciComponents]
  rename_i i j
  rw [←intrinsic_round]
  unfold intrinsicRicci
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  unfold graphSecond
  ring

def roundRicci {n:ℕ}(F:ℝ→ℝ)(u:ℝ)(a b:Ix n):ℝ:=radialRicci F u a b+angularRicci u (F u) a b
theorem actual_round_ricci {n:ℕ}{F D:ℝ→ℝ}{u dd:ℝ}(up:0<u)
    (hf:∀t>0,HasDerivAt F (D t) t)(hd:HasDerivAt D dd u)(a b:Ix n):
    roundRicci F u a b=radialRicciComponents u (F u) (D u) dd a b+angularRicciComponents a b:=by
  unfold roundRicci
  rw [actual_radial_ricci up hf hd,angular_ricci_actual up]
#print axioms actual_radial_ricci
#print axioms actual_angularSecond
#print axioms angular_ricci_actual
#print axioms actual_round_ricci
end AdS5CFT4.Moduli.Localized
