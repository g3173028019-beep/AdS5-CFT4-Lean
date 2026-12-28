import AdS5CFT4.Perturbative.FourCuspEdges
import AdS5CFT4.Perturbative.FourCuspSubtraction
import AdS5CFT4.Perturbative.FourCuspWilsonUncut

/-! # Four null cusps: independently derived weak and strong finite shape

The one-gluon Wilson kernel (two finite opposite edge pairs after removal
of the adjacent cusp terms) and the radially regulated actual string area
with four independently calibrated local cusp counterterms both have the
same log²(T/S) shape. Their coefficients are the physical cusp units already
fixed by high-spin GKP. This is a Wilson-loop/classical string shape test,
not a proof of T-duality of quantum amplitudes, BDS, or an all-loop result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Set MeasureTheory Filter NullCusp Radial Wilson Penrose
open AdS5CFT4.Moduli
open scoped Topology
set_option linter.unusedSimpArgs false

theorem x_range (h : ℝ) : Set.range (xcoord h)=Ioo 0 1:=by
  ext x;constructor
  · rintro ⟨t,rfl⟩;unfold xcoord;exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith [exp_pos h])⟩
  · rintro ⟨p,q⟩;have m : 0<1-x:=by linarith
    refine ⟨log (exp h*x/(1-x)),?_⟩;unfold xcoord
    rw [exp_log (by positivity)];have R : exp h+exp h*x/(1-x)≠0:=by positivity
    apply (div_eq_iff R).2;field_simp [m.ne'];ring

theorem normalize (s k x y : ℝ) (S0 : s≠0) :
    (s+s*k)*x*(1-x)/((1-x)*(1-y)*s+x*y*(s*k))=(1+k)*x*(1-x)/((1-x)*(1-y)+k*x*y):=by
  rw [show (s+s*k)*x*(1-x)=s*((1+k)*x*(1-x)) by ring,show (1-x)*(1-y)*s+x*y*(s*k)=s*((1-x)*(1-y)+k*x*y) by ring,mul_div_mul_left _ _ S0]

set_option maxHeartbeats 400000 in
theorem physical_kernel {a b : ℝ} (A : 0<a) (B : |b|<1) (t y : ℝ) :
    let h:=log (T a b/S a b);let x:=xcoord h t
    let p:=edgeX a b 1 1;let q:=edgeX a b (-1) 1;let r:=edgeX a b (-1) (-1);let s:=edgeX a b 1 (-1);
    -(2*minkowski4 (q-p) (s-r))*x*(1-x)/dist (chord x p q) (chord y r s)=F h t y :=by
  let h:=log (T a b/S a b);let x:=xcoord h t
  have P : 0<S a b:=by
    have l : 0<1+b:=by linarith [(abs_lt.mp B).1]
    unfold S;positivity
  have Q : 0<T a b:=by
    have l : 0<1-b:=by linarith [(abs_lt.mp B).2]
    unfold T;positivity
  have E : T a b=S a b*exp h:=by dsimp [h];rw [exp_log (div_pos Q P)];field_simp
  obtain ⟨D,N,_⟩:=opposite_propagator (a:=a) B x y
  dsimp only at D N ⊢
  rw [D,N,neg_neg];change (S a b+T a b)*x*(1-x)/((1-x)*(1-y)*S a b+x*y*T a b)=_
  calc _=(S a b+S a b*exp h)*x*(1-x)/((1-x)*(1-y)*S a b+x*y*(S a b*exp h)) :=
         congrArg (fun k=>(S a b+k)*x*(1-x)/((1-x)*(1-y)*S a b+x*y*k)) E
       _=_:=normalize _ _ _ _ P.ne' 

def weakShape (g2 cr h : ℝ) :=g2*cr/(8*π^2)*(
    ((∫t,oneEdge h t)-(∫t,oneEdge 0 t))+((∫t,oneEdge (-h) t)-(∫t,oneEdge 0 t)))

theorem finite_shape (lam h : ℝ) (N : ℕ) :
    weakShape (lam/N) (Cf N) h=fundWilsonUnit lam N*h^2 :=by
  rw [weakShape,full_exchange,full_exchange,ray_unit,weakFund];ring

theorem independent_shape {a b : ℝ} (A : 0<a) (B : |b|<1) (lam tau : ℝ) :
    let h:=log (T a b/S a b)
    Tendsto (fun N : ℕ=>weakShape (lam/N) (Cf N) h) atTop (𝓝 (lam/(16*π^2)*h^2)) ∧
    Tendsto (actionDiff tau (dplus a b) (dminus a b)) atTop (𝓝 (tau/(8*π)*h^2)) :=by
  dsimp only;constructor
  · simpa only [finite_shape,ray_unit] using (planar_weak lam).mul_const ((log (T a b/S a b))^2)
  · simpa only [(string_unit tau).1] using actual_strong_shape A B tau

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.physical_kernel
#print axioms AdS5CFT4.Perturbative.FourCusp.independent_shape
