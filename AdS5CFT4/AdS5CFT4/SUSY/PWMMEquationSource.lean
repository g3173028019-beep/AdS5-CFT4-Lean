import AdS5CFT4.SUSY.PWMMEquation
/-! Binding the actual four-dimensional gauge/scalar equations (bosonic
sector of the source action) to the reduced equations. All colour
matrices and time jets are arbitrary. The whole original invariant
source is independent of q in the measured sphere frame, so there are
no sourced nonsinglet bosonic coefficients. This is a local classical
field-equation truncation (no assertion about quantum KK loops). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
variable {N:ℕ}
def electric(A:CMat N)(X V:XYZ N):XYZ N:=fun i=>covV A (V i) (X i)
def actualAc(R:ℝ)(A:CMat N)(X:XYZ N)(q:H):Ix→CMat N
 | none=>A
 | some i=>form R X q (E R i q)
def actualFup(R:ℝ)(A:CMat N)(X V:XYZ N)(q:H):Ix→Ix→CMat N
 | none,none=>0
 | none,some i=> -covV A (V i) (form R X q (E R i q))
 | some i,none=>covV A (V i) (form R X q (E R i q))
 | some i,some j=>actualSpatialF R X q i j
theorem ac_read(R:ℝ)(hr:R≠0)(A:CMat N)(X:XYZ N){q:H}(hq:‖q‖=1):
 actualAc R A X q=Ac A X:=by
 funext μ;rcases μ with (_|i)
 · rfl
 · simp [actualAc,Ac,form_component R hr X i hq]
theorem fup_read(R:ℝ)(hr:R≠0)(A:CMat N)(X V:XYZ N){q:H}(hq:‖q‖=1):
 actualFup R A X V q=Fup R X (electric A X V):=by
 funext μ ν
 rcases μ with (_|i)<;>rcases ν with (_|j)
 all_goals simp [actualFup,Fup,electric,form_component R hr X _ hq,actual_spatial_curvature R hr X hq]
def raisedGrad(A:Ix→CMat N)(Φ V:CMat N):Ix→CMat N
 | none=> -covV (A none) V Φ
 | some i=>gradΦ (A (some i)) Φ
def gaugeMatter(A:Ix→CMat N)(Φ W:SIX N)(ν:Ix):CMat N:=
 ∑a:Fin 6,Complex.I • bracket (Φ a) (raisedGrad A (Φ a) (W a) ν)
def originalGaugeResidual(R:ℝ)(A:CMat N)(X V E0d:XYZ N)(Φ W:SIX N)(q:H)(ν:Ix):CMat N:=
 fieldDiv R (actualAc R A X q) (actualFup R A X V q) (Ftup E0d) ν+
 gaugeMatter (actualAc R A X q) Φ W ν
def gaussEq(A:CMat N)(X V:XYZ N)(Φ W:SIX N):CMat N:=
 (∑i:Fin 3,gradΦ (X i) (electric A X V i))+
 ∑a:Fin 6,gradΦ (Φ a) (covV A (W a) (Φ a))
def vectorEq(R:ℝ)(A:CMat N)(X V E0d:XYZ N)(Φ W:SIX N)(j:Fin 3):CMat N:=
 -covV A (E0d j) (electric A X V j)+
 (∑i:Fin 3,gradΦ (X i) (spatialF R X i j))+(-α R) • magnetic R X j-
 ∑a:Fin 6,gradΦ (Φ a) (gradΦ (X j) (Φ a))
theorem actual_gauss(R:ℝ)(hr:R≠0)(A:CMat N)(X V E0d:XYZ N)(Φ W:SIX N){q:H}(hq:‖q‖=1):
 originalGaugeResidual R A X V E0d Φ W q none=gaussEq A X V Φ W:=by
 rw [originalGaugeResidual,ac_read R hr A X hq,fup_read R hr A X V hq,actual_time_div]
 unfold gaugeMatter gaussEq
 simp only [raisedGrad,Ac,gradΦ,bracket,mul_neg,neg_mul,neg_sub,smul_sub,smul_neg,neg_smul] 
theorem actual_vector(R:ℝ)(hr:R≠0)(A:CMat N)(X V E0d:XYZ N)(Φ W:SIX N){q:H}(hq:‖q‖=1)(j:Fin 3):
 originalGaugeResidual R A X V E0d Φ W q (some j)=vectorEq R A X V E0d Φ W j:=by
 rw [originalGaugeResidual,ac_read R hr A X hq,fup_read R hr A X V hq,actual_spatial_div]
 unfold gaugeMatter vectorEq
 simp only [raisedGrad,Ac,gradΦ,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,neg_neg]
def scalarSource(Φ:SIX N)(a:Fin 6):CMat N:=
 ∑b:Fin 6,bracket (Φ b) (bracket (Φ a) (Φ b))
def originalScalarResidual(R:ℝ)(A:CMat N)(X:XYZ N)(Φ W Wd:SIX N)(a:Fin 6):CMat N:=
 scalarLap R A X (Φ a) (W a) (Wd a)-
 ((sc R/6:ℝ):ℂ) • Φ a+scalarSource Φ a
def scalarEq(R:ℝ)(A:CMat N)(X:XYZ N)(Φ W Wd:SIX N)(a:Fin 6):CMat N:=
 -covV A (Wd a) (covV A (W a) (Φ a))+
 (∑i:Fin 3,gradΦ (X i) (gradΦ (X i) (Φ a)))-
 (((1/R^2:ℝ):ℂ) • Φ a)+scalarSource Φ a
theorem actual_scalar(R:ℝ)(hr:R≠0)(A:CMat N)(X:XYZ N)(Φ W Wd:SIX N)(a:Fin 6):
 originalScalarResidual R A X Φ W Wd a=scalarEq R A X Φ W Wd a:=by
 rw [originalScalarResidual,actual_scalar_lap,scalar_curvature R hr]
 have H:6/R^2/6=1/R^2:=by ring
 rw [H];rfl
theorem all_original_gauge_rows(R:ℝ)(hr:R≠0)(A:CMat N)(X V E0d:XYZ N)(Φ W:SIX N)
 {q:H}(hq:‖q‖=1):
 (∀ν:Ix,originalGaugeResidual R A X V E0d Φ W q ν=0)↔
 gaussEq A X V Φ W=0∧∀j:Fin 3,vectorEq R A X V E0d Φ W j=0:=by
 constructor
 · intro h
   exact ⟨actual_gauss R hr A X V E0d Φ W hq ▸ h none,
    fun j=>actual_vector R hr A X V E0d Φ W hq j ▸ h (some j)⟩
 · intro h ν
   rcases ν with (_|j)
   · rw [actual_gauss R hr A X V E0d Φ W hq];exact h.1
   · rw [actual_vector R hr A X V E0d Φ W hq];exact h.2 j
#print axioms fup_read
#print axioms actual_gauss
#print axioms actual_vector
#print axioms actual_scalar
#print axioms all_original_gauge_rows
end AdS5CFT4.SUSY.PWMM
