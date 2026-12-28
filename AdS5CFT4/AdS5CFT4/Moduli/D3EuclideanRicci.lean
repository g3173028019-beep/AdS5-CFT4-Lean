import AdS5CFT4.Moduli.D3GlobalRicci

/-! Real, positive-signature curvature of the Euclidean saddle, not just
its Lorentzian continuation. The radial Christoffel coefficients below
use actual metric derivatives. The noncoordinate Koszul term is the same
round-sphere coefficient as in the ingoing frame: the angular block is
identical and the two base directions commute with the unit-quaternion
fields. Only the five diagonal components enter the action. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Black Black.Ix Filter Set
open scoped BigOperators Topology

def eDiag (f : ℝ→ℝ) (u : ℝ) : Ix→ℝ | v=>f u | r=>(f u)⁻¹ | x _=>u^2

def staticGamma (f : ℝ→ℝ) (u : ℝ) (k a b : Ix) :=
  (eDiag f u k)⁻¹/2 * ((if a=r ∧ k=b then deriv (fun t ↦ eDiag f t k) u else 0) +
    (if b=r ∧ k=a then deriv (fun t ↦ eDiag f t k) u else 0) -
    (if k=r ∧ a=b then deriv (fun t ↦ eDiag f t a) u else 0)) +
  koszulCorrection u (f u) k a b

def staticSym (u f d : ℝ) : Ix→Ix→Ix→ℝ
  | v,v,r | v,r,v => d/(2*f)
  | r,v,v => -f*d/2
  | r,r,r => -d/(2*f)
  | r,x i,x j => if i=j then -f*u else 0
  | x i,r,x j | x i,x j,r => if i=j then 1/u else 0
  | x k,x i,x j => AdS4CFT3.OneLoop.Frame.eps i j k
  | _,_,_=>0

theorem euclidean_symbols {f : ℝ→ℝ} {d u : ℝ} (hu : 0<u) (h : HasDerivAt f d u)
    (hp : 0<f u) (k a b : Ix) :
    staticGamma f u k a b=staticSym u (f u) d k a b := by
  have di : deriv (fun t ↦ (f t)⁻¹) u = -d/(f u)^2 := by
    change deriv f⁻¹ u = _
    exact (h.inv hp.ne').deriv
  have du : deriv (fun t : ℝ ↦ t^2) u=2*u := by simpa using ((hasDerivAt_id u).pow 2).deriv
  rw [staticGamma,koszul_exact hu]
  cases k <;> cases a <;> cases b <;> simp [staticSym,angular,eDiag,h.deriv,di,du]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [hp.ne',hu.ne'] <;> ring

def staticTrace (f : ℝ→ℝ) (u : ℝ) (a : Ix) := sum5 (fun k ↦ staticGamma f u k k a)

def staticRicDiag (f : ℝ→ℝ) (u : ℝ) (a : Ix) :=
  deriv (fun t ↦ staticGamma f t r a a) u -
  (if a=r then deriv (fun t ↦ staticTrace f t a) u else 0) +
  sum5 (fun k ↦ sum5 (fun l ↦
    staticGamma f u k k l*staticGamma f u l a a -
    staticGamma f u k a l*staticGamma f u l k a -
    bracketCoeff l k a*staticGamma f u k l a))

def rPiece (u f d dd : ℝ) : Ix→ℝ
  | v=>-(d^2+f*dd)/2 | r=>-(dd*f-d^2)/(2*f^2) | x _=>-(d*u+f)

theorem d_radial_piece {f d : ℝ→ℝ} {u dd : ℝ} (hu : 0<u) (hp : 0<f u)
    (hf : ∀t>0,HasDerivAt f (d t) t) (hd : HasDerivAt d dd u) (a : Ix) :
    deriv (fun t ↦ staticGamma f t r a a) u = rPiece u (f u) (d u) dd a := by
  have ev : (fun t ↦ staticGamma f t r a a) =ᶠ[𝓝 u] (fun t ↦ staticSym t (f t) (d t) r a a) := by
    filter_upwards [eventually_gt_nhds hu,show ∀ᶠ t in 𝓝 u,0<f t from (hf _ hu).continuousAt (Ioi_mem_nhds hp)] with t ht he
    exact euclidean_symbols ht (hf _ ht) he r a a
  rw [ev.deriv_eq]
  cases a <;> simp only [staticSym,rPiece,ite_true]
  · apply HasDerivAt.deriv
    apply (((hf _ hu).neg.mul hd).div_const 2).congr_deriv
    simp; ring
  · apply HasDerivAt.deriv
    apply (hd.neg.div ((hf _ hu).const_mul 2) (by positivity)).congr_deriv
    simp
    field_simp [hp.ne']; ring
  · apply HasDerivAt.deriv
    apply ((hf _ hu).neg.mul (hasDerivAt_id u)).congr_deriv
    simp; ring

theorem d_radial_trace {f d : ℝ→ℝ} {u : ℝ} (hu : 0<u) (hp : 0<f u)
    (hf : ∀t>0,HasDerivAt f (d t) t) :
    deriv (fun t ↦ staticTrace f t r) u = -3/u^2 := by
  have e : (fun t ↦ staticTrace f t r) =ᶠ[𝓝 u] (fun t ↦ 3/t) := by
    filter_upwards [eventually_gt_nhds hu,show ∀ᶠ t in 𝓝 u,0<f t from (hf _ hu).continuousAt (Ioi_mem_nhds hp)] with t ht he
    simp [staticTrace,sum5,euclidean_symbols ht (hf _ ht) he,staticSym]
    ring
  rw [e.deriv_eq]
  apply HasDerivAt.deriv
  apply ((hasDerivAt_const u (3:ℝ)).div (hasDerivAt_id u) hu.ne').congr_deriv
  simp

def euclideanScalar (L m u : ℝ) := sum5 (fun a ↦ staticRicDiag (F L m) u a/eDiag (F L m) u a)

theorem euclidean_Ricci_Einstein {L m u : ℝ} (hL : 0<L) (hu : 0<u) (hp : 0<F L m u)
    (a : Ix) : staticRicDiag (F L m) u a=(-4/L^2)*eDiag (F L m) u a := by
  have hf := fun (t : ℝ) (ht : 0<t) ↦ dF L m ht
  rw [staticRicDiag,d_radial_piece hu hp hf (ddF L m hu)]
  simp only [euclidean_symbols hu (hf _ hu) hp]
  rcases a with (_|_|i) <;> try fin_cases i
  all_goals norm_num [rPiece,sum5,Fin.sum_univ_three,staticSym,d_radial_trace hu hp hf,
    bracketCoeff,angular,eDiag,AdS4CFT3.OneLoop.Frame.eps]
  all_goals field_simp [hp.ne',hu.ne',hL.ne']
  all_goals simp only [F,FD,FDD]
  all_goals field_simp [hu.ne',hL.ne'] <;> ring

theorem Euclidean_scalar_on_shell {L m u : ℝ} (hL : 0<L) (hu : 0<u) (hp : 0<F L m u) :
    euclideanScalar L m u= -20/L^2 := by
  unfold euclideanScalar
  simp [sum5,euclidean_Ricci_Einstein hL hu hp,eDiag,hp.ne',hu.ne']
  ring

#print axioms euclidean_symbols
#print axioms Euclidean_scalar_on_shell
end AdS5CFT4.Moduli.Global
