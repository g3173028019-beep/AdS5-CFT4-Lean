import AdS5CFT4.Localization.BoundaryNeumannFree
/-! Unit Euclidean AdS₄ Poincaré chart for the constant-traceless
boundary shape mode of Waddell arXiv:2612.17536 eqs.(7.35)–(7.39).
Derive the original coordinate metric connection, not a postulated
spin-two mass. Only the separated 10d linear spin-two equation
itself is an external IIB input. -/
noncomputable section
open Finset Matrix
namespace AdS5CFT4.Localization.BoundaryShape
abbrev I4:=Fin 4

def δ(i j:I4):ℝ:=if i=j then 1 else 0
def g(u:ℝ)(i j:I4):ℝ:=δ i j/u^2
def gi(u:ℝ)(i j:I4):ℝ:=u^2*δ i j
theorem metric_inverse{u:ℝ}(U:0<u):
    (Matrix.of (g u))*Matrix.of (gi u)=1:=by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp_rw [Matrix.of_apply,g,gi,δ]
  by_cases E:i=j
  · subst j;rw [sum_eq_single i]
    · simp;field_simp [U.ne']
    · intro k _ K;simp [K,K.symm]
    · simp
  · rw [if_neg E,sum_eq_zero]
    intro k _
    by_cases K:i=k
    · subst k;simp [E]
    · simp [K]
theorem metric_diff{u:ℝ}(U:0<u)(i j:I4):
    HasDerivAt (fun v:ℝ↦g v i j) (-2*δ i j/u^3) u:=by
  unfold g
  apply ((hasDerivAt_const u (δ i j)).div (hasDerivAt_pow 2 u) (pow_ne_zero _ U.ne')).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,zero_sub]
  field_simp [U.ne']
def dg(u:ℝ)(k i j:I4):ℝ:=if k=0 then deriv (fun v:ℝ↦g v i j) u else 0
theorem dg_exact{u:ℝ}(U:0<u)(k i j:I4):dg u k i j=δ k 0*(-2*δ i j/u^3):=by
  unfold dg δ
  rw [(metric_diff U i j).deriv]
  by_cases H:k=0 <;>simp [H,δ]

def Γ(u:ℝ)(a k i:I4):ℝ:=1/2*∑l:I4,gi u a l*(dg u k l i+dg u i l k-dg u l k i)
def gamma(a k i:I4):ℝ:= -(δ a k*δ i 0)-δ a i*δ k 0+δ k i*δ a 0
theorem actual_Γ{u:ℝ}(U:0<u)(a k i:I4):Γ u a k i=gamma a k i/u:=by
  unfold Γ gamma gi
  simp_rw [dg_exact U]
  rw [sum_eq_single a]
  · have H:δ a a=1:=by simp [δ]
    rw [H]
    field_simp [U.ne']
    ring
  · intro l _ L
    simp [δ,L.symm]
  · simp

#print axioms metric_inverse
#print axioms actual_Γ
end AdS5CFT4.Localization.BoundaryShape
