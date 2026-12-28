import AdS5CFT4.Localization.BetaSuperpotential
/-! # Equal-mass N=1* chiral potential
Polchinski–Strassler hep-th/0003136 eqs (1),(4),(6):
after removing the common nonzero 2√2/gYM² factor and putting c=m/√2,
W=Tr(X[Y,Z])+c/2 Tr(X²+Y²+Z²).
This is the *mass-deformed* superpotential, not the real beta deformation.
Its exact directional coefficients (including the quadratic mass remainder)
and trace pairing give the full F equations on complex traceless matrices.
The supersymmetric physical sum-of-squares form is the stipulated classical
input; not a proof of quantum vacua or protected effective W.
-/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.N1StarPotential
open BetaSuperpotential hiding W FX FY FZ energy
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def W(c:ℂ)(X Y Z:M ι):ℂ:=
  BetaSuperpotential.W 1 X Y Z+c/2*(trace (X*X)+trace (Y*Y)+trace (Z*Z))
def F(c:ℂ)(X Y Z:M ι):M ι:=BetaSuperpotential.comm Y Z+c • X
def energy(c:ℂ)(X Y Z:M ι):ℝ:=norm2 (F c X Y Z)+norm2 (F c Y Z X)+norm2 (F c Z X Y)+norm2 (D X Y Z)
theorem shifted_square(t:ℂ)(X H:M ι):
    trace ((X+t • H)*(X+t • H))=trace (X*X)+2*t*trace (H*X)+t^2*trace (H*H):=by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    trace_add,trace_smul,smul_eq_mul]
  rw [trace_mul_comm X H];ring
theorem actual_variation_X(c t:ℂ)(X Y Z H:M ι):
    W c (X+t • H) Y Z-W c X Y Z=t*trace (H*F c X Y Z)+c/2*t^2*trace (H*H):=by
  unfold W F
  rw [BetaSuperpotential.variation_X,shifted_square]
  simp [BetaSuperpotential.FX,BetaSuperpotential.comm,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul]
  ring
theorem actual_variation_Y(c t:ℂ)(X Y Z H:M ι):
    W c X (Y+t • H) Z-W c X Y Z=t*trace (H*F c Y Z X)+c/2*t^2*trace (H*H):=by
  unfold W F
  rw [BetaSuperpotential.variation_Y,shifted_square]
  simp [BetaSuperpotential.FY,BetaSuperpotential.comm,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul]
  ring
theorem actual_variation_Z(c t:ℂ)(X Y Z H:M ι):
    W c X Y (Z+t • H)-W c X Y Z=t*trace (H*F c Z X Y)+c/2*t^2*trace (H*H):=by
  unfold W F
  rw [BetaSuperpotential.variation_Z,shifted_square]
  simp [BetaSuperpotential.FZ,BetaSuperpotential.comm,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul]
  ring

theorem ftrace(c:ℂ){X:M ι}(HX:trace X=0)(Y Z:M ι):trace (F c X Y Z)=0:=by
  unfold F BetaSuperpotential.comm
  simp [trace_mul_comm Y Z,HX]
theorem tracefree_pairing{A:M ι}(HA:trace A=0):
    (∀H:M ι,trace H=0→trace (H*A)=0)↔A=0:=by
  constructor
  · intro J
    by_cases E:Fintype.card ι=0
    · have H:IsEmpty ι:=Fintype.card_eq_zero_iff.mp E
      letI:=H
      ext i;exact isEmptyElim i
    · let n:ℂ:=Fintype.card ι
      have N:n≠0:=by dsimp [n];exact_mod_cast E
      apply Matrix.ext_iff_trace_mul_left.mpr
      intro H
      let K:=H-(trace H/n) • (1:M ι)
      have T:trace K=0:=by
        simp [K,trace_sub,trace_smul,trace_one,←show (Fintype.card ι:ℂ)=n from rfl]
        change trace H-trace H/n*n=0
        rw [div_mul_cancel₀ _ N,sub_self]
      have Q:=J K T
      simp only [K,Matrix.sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,HA,mul_zero,sub_zero,Matrix.mul_zero,trace_zero] at Q ⊢
      exact Q
  · rintro rfl H _;simp
/-- For SU(N) with all chiral matrices traceless, directional linear
coefficients vanish on precisely the unprojected F-flat equations.
The tracefree issue differs from beta≠0, since the commutator trace is zero. -/
theorem su_tracefree_stationary(c:ℂ){X Y Z:M ι}(HX:trace X=0)(HY:trace Y=0)(HZ:trace Z=0):
    ((∀H:M ι,trace H=0→trace (H*F c X Y Z)=0)∧
      (∀H:M ι,trace H=0→trace (H*F c Y Z X)=0)∧
      (∀H:M ι,trace H=0→trace (H*F c Z X Y)=0))↔
    F c X Y Z=0 ∧ F c Y Z X=0 ∧ F c Z X Y=0:=by
  rw [tracefree_pairing (ftrace c HX Y Z),tracefree_pairing (ftrace c HY Z X),
    tracefree_pairing (ftrace c HZ X Y)]
theorem zero_energy(c:ℂ)(X Y Z:M ι):
    energy c X Y Z=0↔F c X Y Z=0 ∧ F c Y Z X=0 ∧ F c Z X Y=0 ∧ D X Y Z=0:=by
  have A:=norm_nonneg (F c X Y Z)
  have B:=norm_nonneg (F c Y Z X)
  have C:=norm_nonneg (F c Z X Y)
  have Q:=norm_nonneg (D X Y Z)
  unfold energy
  simp only [←BetaSuperpotential.norm_zero]
  constructor
  · intro E;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨A,B,C,Q⟩;rw [A,B,C,Q];ring

#print axioms actual_variation_X
#print axioms actual_variation_Y
#print axioms actual_variation_Z
#print axioms su_tracefree_stationary
#print axioms zero_energy
end AdS5CFT4.Localization.N1StarPotential
