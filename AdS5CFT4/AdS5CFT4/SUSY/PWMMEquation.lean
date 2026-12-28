import AdS5CFT4.SUSY.PWMMAction
/-! Original bosonic Yang--Mills field equations in the actual noncoordinate
orthonormal frame.  On right-invariant fields all coefficient derivatives
in spatial directions vanish, but the connection on tensor indices does
NOT vanish.  The local covariant divergence is evaluated with both
Levi--Civita terms, yielding the magnetic −2/R contribution in the
spatial equation. Time-derivative slots are actual coefficient jets. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
variable {N:ℕ}
abbrev Ix:=Localization.CommutingCylinder.Ix
def Ac (A:CMat N)(X:XYZ N):Ix→CMat N
 | none=>A
 | some i=>X i
def Fup(R:ℝ)(X E0:XYZ N):Ix→Ix→CMat N
 | none,none=>0
 | none,some i=> -E0 i
 | some i,none=>E0 i
 | some i,some j=>spatialF R X i j
def Ftup(E0d:XYZ N):Ix→Ix→CMat N
 | none,some i=> -E0d i
 | _,_=>0
def fieldDiv(R:ℝ)(A:Ix→CMat N)(F Ft:Ix→Ix→CMat N)(ν:Ix):CMat N:=
 ∑μ:Ix,((if μ.isNone then Ft μ ν else 0)+gradΦ (A μ) (F μ ν)+
  ∑ρ:Ix, ((lc R μ μ ρ:ℂ) • F ρ ν+(lc R ν μ ρ:ℂ) • F μ ρ))
lemma lc_diagonal(R:ℝ)(μ ρ:Ix):lc R μ μ ρ=0:=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 rcases μ with (_|μ)<;>rcases ρ with (_|ρ)
 all_goals try fin_cases μ
 all_goals try fin_cases ρ
 all_goals simp [Localization.CommutingCylinder.eps,eps]
lemma lc_spatial(R:ℝ)(j i k:Fin 3):
 lc R (some j) (some i) (some k)=(-1/R)*eps i k j:=by
 rw [lc,Localization.CommutingCylinder.actual_connection];rfl
lemma lc_time₁(R:ℝ)(μ ρ:Ix):lc R none μ ρ=0:=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 rcases μ <;>rcases ρ <;>simp [Localization.CommutingCylinder.eps]
lemma lc_time₂(R:ℝ)(ν ρ:Ix):lc R ν none ρ=0:=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 rcases ν <;>rcases ρ <;>simp [Localization.CommutingCylinder.eps]
lemma lc_time₃(R:ℝ)(ν μ:Ix):lc R ν μ none=0:=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 rcases ν <;>rcases μ <;>simp [Localization.CommutingCylinder.eps]
lemma grad_zero_right(A:CMat N):gradΦ A 0=0:=by simp [gradΦ,bracket]
lemma grad_neg(A B:CMat N):gradΦ A (-B)= -gradΦ A B:=by simp [gradΦ,bracket,mul_neg,neg_mul,neg_sub,smul_neg] <;>module
theorem actual_time_div(R:ℝ)(A:CMat N)(X E0 E0d:XYZ N):
 fieldDiv R (Ac A X) (Fup R X E0) (Ftup E0d) none=
 ∑i:Fin 3,gradΦ (X i) (E0 i):=by
 unfold fieldDiv
 rw [Fintype.sum_option]
 simp only [lc_diagonal,lc_time₁,Complex.ofReal_zero,zero_smul,zero_add,Finset.sum_const_zero,add_zero,Ac,Fup,Ftup,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false,grad_zero_right]
lemma mag_connection(R:ℝ)(X:XYZ N)(j:Fin 3):
 (∑i:Fin 3,∑k:Fin 3,(((-1/R)*eps i k j:ℝ):ℂ) • spatialF R X i k)=
 (-α R) • magnetic R X j:=by
 fin_cases j <;>simp [Fin.sum_univ_three,eps,magnetic,cyc₁,cyc₂,α]
 · rw [spatialF_skew R X 2 1,smul_neg]
   module
 · rw [spatialF_skew R X 0 2,smul_neg]
   module
 · rw [spatialF_skew R X 1 0,smul_neg]
   module
set_option maxHeartbeats 600000 in
theorem actual_spatial_div(R:ℝ)(A:CMat N)(X E0 E0d:XYZ N)(j:Fin 3):
 fieldDiv R (Ac A X) (Fup R X E0) (Ftup E0d) (some j)=
 -covV A (E0d j) (E0 j)+
 ∑i:Fin 3,gradΦ (X i) (spatialF R X i j)+(-α R) • magnetic R X j:=by
 unfold fieldDiv
 rw [Fintype.sum_option]
 simp only [lc_diagonal,Complex.ofReal_zero,zero_smul,zero_add,Fintype.sum_option,
  lc_time₂,lc_time₃,Ftup,Ac,Fup,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false,
  grad_neg,lc_spatial,Finset.sum_const_zero,add_zero]
 rw [Finset.sum_add_distrib,mag_connection]
 rw [show covV A (E0d j) (E0 j)=E0d j+gradΦ A (E0 j) by rfl,neg_add]
 abel
/-- Original scalar covariant wave operator: the trace of the
Levi--Civita correction vanishes in this frame, not the whole connection. -/
def covGradient(A:CMat N)(X:XYZ N)(Φ Φd:CMat N):Ix→CMat N
 | none=>covV A Φd Φ
 | some i=>gradΦ (X i) Φ
def scalarLap(R:ℝ)(A:CMat N)(X:XYZ N)(Φ Φd Φcovd:CMat N):CMat N:=
 ∑i:Ix,((Localization.CommutingCylinder.sign i:ℝ):ℂ) •
 ((if i.isNone then Φcovd else 0)+gradΦ (Ac A X i) (covGradient A X Φ Φd i)-
    ∑k:Ix,(lc R k i i:ℂ) • covGradient A X Φ Φd k)
lemma lc_lower_diagonal(R:ℝ)(k i:Ix):lc R k i i=0:=by
 rw [lc,Localization.CommutingCylinder.actual_connection]
 rcases i with (_|i)<;>rcases k with (_|k)
 all_goals try fin_cases i
 all_goals try fin_cases k
 all_goals simp [Localization.CommutingCylinder.eps,eps]
theorem actual_scalar_lap(R:ℝ)(A:CMat N)(X:XYZ N)(Φ Φd Φcovd:CMat N):
 scalarLap R A X Φ Φd Φcovd=
 -covV A Φcovd (covV A Φd Φ)+
 ∑i:Fin 3,gradΦ (X i) (gradΦ (X i) Φ):=by
 simp [scalarLap,lc_lower_diagonal,Fintype.sum_option,Localization.CommutingCylinder.sign,
  Ac,covGradient,covV,gradΦ] <;>abel
#print axioms actual_time_div
#print axioms actual_spatial_div
#print axioms actual_scalar_lap
end AdS5CFT4.SUSY.PWMM
