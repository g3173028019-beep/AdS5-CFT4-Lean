import AdS5CFT4.Gauge.ChaosEFRow
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! # Local inverse entries needed by the horizon vv curvature
The archived full coordinate-by-coordinate inverse derivative is not
rebuilt. The EF inverse at zeroth order is an involutive permutation;
this collapses the two inverse sums in each required differentiated
Christoffel to one row, before any component expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Fast
open AdS4CFT3.Planar.Hor
def val (z:D) (e:ℂ):=z.fst+e*z.snd
theorem lin (w:D):Rep (val w) w:=by
  refine ⟨by simp [val],?_⟩
  unfold val;convert (hasDerivAt_const (0:ℂ) w.fst).fun_add ((hasDerivAt_id' (0:ℂ)).mul_const w.snd) using 1 <;>ring
theorem neg {f:ℂ→ℂ} {x:D} (h:Rep f x):Rep (fun t=> -f t) (-x):=⟨by simp [h.1],h.2.neg⟩
def reci (w:D):D:=j w.fst⁻¹ (-w.snd/w.fst^2)
theorem inv {f:ℂ→ℂ} {x:D} (h:Rep f x) (p:x.fst≠0):Rep (fun t=>(f t)⁻¹) (reci x):=by
  have z:f 0≠0:=by rwa [h.1]
  exact ⟨by simp [reci,h.1],by convert h.2.inv z using 1 <;>simp [reci,h.1] <;>ring⟩
def invCurve (A:Sound) (e:ℂ) (i k:Idx):ℂ:=
  if (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) then 1
  else if i=1 ∧ k=1 then -val (j 0 A.h.v) e+(val (j 0 A.x.v) e)^2*(val (j 1 A.t.v) e)⁻¹
  else if (i=1 ∧ k=2) ∨ (i=2 ∧ k=1) then -val (j 0 A.x.v) e*(val (j 1 A.t.v) e)⁻¹
  else if i=2 ∧ k=2 then (val (j 1 A.t.v) e)⁻¹ else if i=3 ∧ k=3 then (val (j 1 A.u.v) e)⁻¹ else 0
theorem true_inverse (A:Sound) (e:ℂ) (T:1+e*A.t.v≠0) (U:1+e*A.u.v≠0)(i k:Idx):
    (S fun l=>val ((tensor A).g i l) e*invCurve A e l k)=if i=k then 1 else 0:=by
  fin_cases i <;>fin_cases k <;>norm_num [S,tensor,back,amp,zeroJ,invCurve,val] <;>field_simp [T,U] <;>ring
theorem iv (A:Sound) (i k:Idx):Rep (fun e=>invCurve A e i k) ((tensor A).gi i k):=by
  have h:=lin (j 0 A.h.v)
  have x:=lin (j 0 A.x.v)
  have t:=inv (lin (j 1 A.t.v)) (by simp)
  have u:=inv (lin (j 1 A.u.v)) (by simp)
  have ti:∀z:ℂ,reci (j 1 z)=j 1 (-z):=by intro z;ext <;>simp [reci]
  rw [ti] at t u
  have rr:= Radd (neg h) (Rmul (Rmul x x) t)
  have rx:= Rmul (neg x) t
  have a:-(j 0 A.h.v)+(j 0 A.x.v)*(j 0 A.x.v)*(j 1 (-A.t.v))=j 0 (-A.h.v):=by ext <;>simp
  have b:-(j 0 A.x.v)*(j 1 (-A.t.v))=j 0 (-A.x.v):=by ext <;>simp
  rw [a] at rr;rw [b] at rx
  fin_cases i <;>fin_cases k <;>norm_num [invCurve,tensor,iback,iamp,zeroJ,pow_two] <;> first | exact rr | simpa only [neg_mul] using rx | exact t | exact u | exact Rconst _
def perm:Idx→Idx:=![1,0,2,3]
theorem perm_left (A:Sound) (i j:Idx):((tensor A).gi i j).fst=if j=perm i then 1 else 0:=by fin_cases i <;>fin_cases j <;>rfl
theorem perm_right (A:Sound) (i j:Idx):((tensor A).gi i j).fst=if i=perm j then 1 else 0:=by fin_cases i <;>fin_cases j <;>rfl
theorem select (f:Idx→ℂ) (j:Idx):S (fun i=>if i=j then f i else 0)=f j:=by fin_cases j <;>simp [S]
def invD {K:Type*} [CommRing K] (gi:Idx→Idx→K) (dg:Idx→Idx→Idx→K) (a i j:Idx):= -S (fun l=>S (fun m=>gi i l*dg a l m*gi m j))
private theorem Ssum {K:Type*}[AddCommMonoid K](f:Idx→K):S f=∑i,f i:=by simp [S,Fin.sum_univ_succ,add_assoc]
private theorem SF (f:Idx→D):(S f).fst=S (fun i=>(f i).fst):=by simp [S]
private theorem SD (f:Idx→D):(S f).snd=S (fun i=>(f i).snd):=by simp [S]
theorem inverse_zero (A:Sound) (d:Idx→Idx→D) (i j:Idx):
 (invD (tensor A).gi (fun _=>d) 0 i j).fst= -(d (perm i) (perm j)).fst:=by
  let g:=(tensor A).gi
  have P (l m): (g i l*d l m*g m j).fst=(if l=perm i then (if m=perm j then (d l m).fst else 0) else 0):=by
    simp only [g,TrivSqZeroExt.fst_mul,perm_left A i l,perm_right A m j];split_ifs <;>simp <;>ring
  unfold invD;change (-(S fun l=>S fun m=>g i l*d l m*g m j)).fst=_
  simp only [TrivSqZeroExt.fst_neg,SF,P]
  simp only [Ssum,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem inverse_linear (A:Sound) (d:Idx→Idx→D) (i j:Idx):
 (invD (tensor A).gi (fun _=>d) 0 i j).snd=
   -((S fun m=>(d (perm i) m).fst*((tensor A).gi m j).snd)+(d (perm i) (perm j)).snd+
        (S fun l=>((tensor A).gi i l).snd*(d l (perm j)).fst)):=by
  let g:=(tensor A).gi
  have P (l m): (g i l*d l m*g m j).snd=
      (if l=perm i then (d l m).fst*(g m j).snd else 0)+
      (if l=perm i then (if m=perm j then (d l m).snd else 0) else 0)+
      (if m=perm j then (g i l).snd*(d l m).fst else 0):=by
    simp only [g,jmul,TrivSqZeroExt.fst_mul,perm_left A i l,perm_right A m j];split_ifs <;>simp <;>ring
  unfold invD;change (-(S fun l=>S fun m=>g i l*d l m*g m j)).snd=_
  simp only [TrivSqZeroExt.snd_neg,SD,P]
  simp only [Ssum,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,g]
set_option maxHeartbeats 1200000 in
theorem needed_inverse (A:Sound) (a i j:Idx) (vv:a=0 ∨ a=i):
   (tensor A).dgi a i j=invD (tensor A).gi (tensor A).dg a i j:=by
  have f: (invD (tensor A).gi (tensor A).dg a i j).fst=_:= inverse_zero A ((tensor A).dg a) i j
  have s: (invD (tensor A).gi (tensor A).dg a i j).snd=_:= inverse_linear A ((tensor A).dg a) i j
  ext
  · rw [f];by_cases ha:a=1 <;> fin_cases i <;>fin_cases j <;>norm_num [tensor,perm,back,iback,dR,zeroJ,ha]
  · rw [s];by_cases ha:a=1 <;> fin_cases i <;>fin_cases j <;>norm_num [tensor,perm,back,amp,iback,iamp,dR,dW,wave,zeroJ,S,ha] <;>ring <;> split_ifs <;> rfl
def surfaceFrame (A:Sound) (e:ℂ):Frame ℂ:=
  ⟨fun i j=>val ((tensor A).g i j) e,invCurve A e,
   fun a i j=>val ((tensor A).dg a i j) e,invD (invCurve A e) (fun a i j=>val ((tensor A).dg a i j) e),
   fun a b i j=>val ((tensor A).dd a b i j) e⟩
theorem rlo (A:Sound) (i a b:Idx):Rep (fun e=>lo (surfaceFrame A e) i a b) (lo (tensor A) i a b):=Rsub (Radd (lin _) (lin _)) (lin _)
theorem rΓ (A:Sound) (i a b:Idx):Rep (fun e=>gamma (surfaceFrame A e) i a b) (gamma (tensor A) i a b):=RS (fun l=>Rmul (iv A i l) (rlo A l a b))
theorem rΓd (A:Sound) (a i j k:Idx) (vv:a=0 ∨ a=i):
   Rep (fun e=>dgamma (surfaceFrame A e) a i j k) (dgamma (tensor A) a i j k):=by
  have di (l):Rep (fun e=>(surfaceFrame A e).dgi a i l) ((tensor A).dgi a i l):=by
    rw [needed_inverse A a i l vv];exact neg (RS fun l=>RS fun m=>Rmul (Rmul (iv A i l) (lin _)) (iv A m _))
  have dl (l):Rep (fun e=>dlo (surfaceFrame A e) a l j k) (dlo (tensor A) a l j k):=Rsub (Radd (lin _) (lin _)) (lin _)
  exact RS fun l=>Radd (Rmul (di l) (rlo A l j k)) (Rmul (iv A i l) (dl l))
theorem Ric00 (A:Sound):Rep (fun e=>fourRic (surfaceFrame A e) 0 0) (fourRic (tensor A) 0 0):=by
  have dv:Rep (fun e=>divergence (surfaceFrame A e) 0 0) (divergence (tensor A) 0 0):=
    RS (fun i=>Rsub (rΓd A i i 0 0 (Or.inr rfl)) (rΓd A 0 i 0 i (Or.inl rfl)))
  exact Radd (Radd dv dv) (RS (fun i=>RS (fun l=>Rsub (Rmul (rΓ A i i l) (rΓ A l 0 0)) (Rmul (rΓ A i 0 l) (rΓ A l 0 i)))))
#print axioms Ric00
end AdS5CFT4.Gauge.Chaos.Fast
