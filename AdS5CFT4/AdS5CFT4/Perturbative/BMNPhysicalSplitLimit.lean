import AdS5CFT4.Perturbative.BMNRawSplitLimit
/-! # Actual parent/daughter BMN frequency scaling.
The fraction y=(J−k+1)/(J+1) controls the daughter length. Connect the
abstract uniform geometric limit to the previously derived physical
finite-chain momentum, at fixed integer parent and daughter mode numbers.
The limiting coefficient is still the raw algebraic overlap, prior to
finite-N multitrace Wick orthogonalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Real Complex Filter
open scoped Topology
def freq (m:ℕ):ℂ:=((2*π*(m:ℝ):ℝ):ℂ)*Complex.I
theorem actual_phase (J m:ℕ):
    Complex.exp (freq m/((J+1:ℕ):ℂ))=momentum J m:=by
  unfold freq momentum angle
  congr 1
  push_cast
  have N:((J:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero J
  field_simp [N] <;>ring
def rawLimitValue (s b c:ℂ):ℂ:=
    Complex.exp c*b*(expRel (s+b)-expRel (s-b))+
    Complex.exp (-c)*b*(expRel (-s+b)-expRel (-s-b))
theorem actual_BMN_raw_limit {J k:ℕ→ℕ} (H:∀n,k n≤J n) (n m:ℕ) {y:ℝ} (Y:0<y)
    (I:Tendsto (fun a=>(((J a+1:ℕ):ℂ))⁻¹) atTop (𝓝 0))
    (R:Tendsto (fun a=>((J a-k a+1:ℕ):ℂ)/((J a+1:ℕ):ℂ)) atTop (𝓝 (y:ℂ))):
    Tendsto (fun a=>rawSplit (J a) (k a) (momentum (J a) n) (momentum (J a-k a) m)) atTop
      (𝓝 (rawLimitValue (freq n*y) (freq m) (freq n*(1-y)))):=by
  let N:ℕ→ℂ:=fun a=>((J a+1:ℕ):ℂ)
  let M:ℕ→ℂ:=fun a=>((J a-k a+1:ℕ):ℂ)
  let u:ℕ→ℂ:=fun a=>freq n/N a
  let v:ℕ→ℂ:=fun a=>freq m/M a
  have NN (a:ℕ):N a≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have MM (a:ℕ):M a≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have I' : Tendsto (fun a=>(M a)⁻¹) atTop (𝓝 0):=by
    have Z:=I.div R (Complex.ofReal_ne_zero.mpr Y.ne')
    rw [zero_div] at Z
    apply Z.congr'
    apply Eventually.of_forall;intro a
    change (N a)⁻¹/(M a/N a)=(M a)⁻¹
    field_simp [NN a,MM a] <;>ring
  have U:Tendsto u atTop (𝓝 0):=by simpa [u,N,div_eq_mul_inv] using I.const_mul (freq n)
  have V:Tendsto v atTop (𝓝 0):=by simpa [v,div_eq_mul_inv] using I'.const_mul (freq m)
  have S:Tendsto (fun a=>M a*u a) atTop (𝓝 (freq n*y)):=by
    apply (R.const_mul (freq n)).congr'
    apply Eventually.of_forall;intro a
    change freq n*(M a/N a)=M a*(freq n/N a)
    ring
  have B:Tendsto (fun a=>M a*v a) atTop (𝓝 (freq m)):=by
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall;intro a
    change freq m=M a*(freq m/M a)
    field_simp [MM a] <;>ring
  have C:Tendsto (fun a=>((k a+1:ℕ):ℂ)*u a) atTop (𝓝 (freq n*(1-y))) :=by
    have Z:=((R.const_sub 1).add I).const_mul (freq n)
    rw [add_zero] at Z
    apply Z.congr'
    apply Eventually.of_forall;intro a
    change freq n*(1-M a/N a+(N a)⁻¹)=((k a+1:ℕ):ℂ)*(freq n/N a)
    field_simp [NN a]
    unfold M N
    push_cast [Nat.cast_sub (H a)]
    ring
  change Tendsto (fun a=>rawSplit (J a) (k a) (momentum (J a) n) (momentum (J a-k a) m))
    atTop (𝓝 (rawLimitValue (freq n*y) (freq m) (freq n*(1-y))))
  unfold rawLimitValue
  apply (raw_limit I' U V S B C).congr'
  apply Eventually.of_forall;intro a
  change rawSplit (J a) (k a) (Complex.exp (freq n/((J a+1:ℕ):ℂ)))
    (Complex.exp (freq m/((J a-k a+1:ℕ):ℂ)))=_
  rw [actual_phase,actual_phase]
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_BMN_raw_limit
