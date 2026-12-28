import AdS5CFT4.Localization.WallGlue
import AdS5CFT4.Localization.WallClosed
/-! # S² is charge conjugation on a genuine family of S⁴ boundary states
Both S insertions are the actual T[SU(N)] quiver matrix integrals.
Gauging uses the trace-free Cartan and Δ²/N!, not full U(N) Lebesgue
space or an unevaluated plane-wave delta. Equalities of packets are
needed only at regular external Cartan points; each internal collision
stratum already has zero Weyl density. -/
open Real Matrix Finset MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
namespace AdS5CFT4.Localization.WallObservable
open WallHyper WallQuiver WallClosed WallCartan WallGlue
def rad {n:ℕ}(x:C n):ℂ:=(WallHyper.Δ (coord x):ℂ)
def classFn {n:ℕ}(ψ:C n→ℂ)(x:C n):=ψ x/rad x
def S {n:ℕ}(f:C n→ℂ)(m:C n):=
  (∫x:C n,Z n (coord m) (coord x)*(rad x)^2*f x)/(n.factorial:ℂ)
theorem delta_neg {n:ℕ}(m:WallHyper.E n):WallHyper.Δ (fun i ↦-m i)=(-1:ℝ)^(n.choose 2)*WallHyper.Δ m:=by
  induction n with
  |zero=>simp [WallHyper.Δ,AdS4CFT3.QuantumGas.pairProd]
  |succ n ih=>
    rw [Δ_cons,Δ_cons m,ih (fun i:Fin n ↦m i.succ),Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    have H(i:Fin n):s (-m i.succ- -m 0)= -s (m i.succ-m 0):=by unfold s;rw [show -m i.succ- -m 0= -(m i.succ-m 0) by ring,mul_neg,sinh_neg];ring
    simp_rw [H,←neg_one_mul (s _)];rw [Finset.prod_mul_distrib];simp;ring
theorem singular {n:ℕ}(m x:C n)(X:¬Function.Injective (coord x)):kernel m x=0:=by
  unfold Function.Injective at X;push_neg at X;obtain ⟨i,j,E,H⟩:=X
  unfold kernel;apply Matrix.det_zero_of_column_eq H;intro k;change phase (coord x i) (coord m k)=phase (coord x j) (coord m k);rw [E]
theorem point {n:ℕ}(m x:C n)(ψ:C n→ℂ):
    Complex.I^(n.choose 2)*rad m*(Z n (coord m) (coord x)*(rad x)^2*classFn ψ x)=kernel m x*ψ x:=by
  by_cases X:Function.Injective (coord x)
  · have R:rad x≠0:=by unfold rad;exact_mod_cast Δ_nonzero X
    have T:=cleared (coord m) (coord x) X
    change (Complex.I^(n.choose 2)*rad x)*rad m*Z n (coord m) (coord x)=kernel m x at T
    rw [←T];unfold classFn;field_simp [R]
  · have R:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
    rw [R,singular m x X];simp
theorem gluing {n:ℕ}(ψ:𝓢(C n,ℂ))(F:Alt ψ)(m:C n)(M:Function.Injective (coord m)):
    S (classFn ψ) m=classFn (lift ψ) m:=by
  have V:=integral ψ F m
  have J:Complex.I^(n.choose 2)*rad m*S (classFn ψ) m=reduced ψ m:=by
    unfold S reduced;rw [mul_div_assoc',←integral_const_mul]
    congr 1;apply integral_congr_ae;filter_upwards with x;exact point m x ψ
  rw [V] at J;unfold classFn at J ⊢;unfold lift
  simp only [SchwartzMap.smul_apply,smul_eq_mul]
  have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  field_simp [R,pow_ne_zero _ Complex.I_ne_zero] at J ⊢
  linear_combination J
theorem congr_regular {n:ℕ}(f g:C n→ℂ)(H:∀ x,Function.Injective (coord x)→f x=g x)(m:C n):S f m=S g m:=by
  unfold S;congr 1;apply integral_congr_ae;filter_upwards with x
  by_cases X:Function.Injective (coord x)
  · rw [H x X]
  · have R:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
    simp [R]
theorem charge_conjugation {n:ℕ}(ψ:𝓢(C n,ℂ))(F:Alt ψ)(m:C n)(M:Function.Injective (coord m)):
    S (S (classFn ψ)) m=classFn ψ (-m):=by
  rw [congr_regular _ _ (gluing ψ F),gluing (lift ψ) (alt_lift ψ F) _ M]
  unfold classFn;rw [square]
  have J:rad (-m)=(-1:ℂ)^(n.choose 2)*rad m:=by
    unfold rad;exact_mod_cast (delta_neg (coord m))
  rw [J];have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,←inv_pow,inv_neg,inv_one];ring
#print axioms gluing
#print axioms charge_conjugation
end AdS5CFT4.Localization.WallObservable
