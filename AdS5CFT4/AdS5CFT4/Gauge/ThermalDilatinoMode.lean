import AdS5CFT4.Gauge.ThermalDilatinoBoost
import AdS5CFT4.Gauge.ThermalDilatinoEnds
/-! The actual two radial chirality components and a selected regular
ingoing spin-frame static branch. The original Dirac equation is
checked before evaluating its UV weights. No QNM family or analytic
ω→0 continuation is inferred from the static solution alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Filter Matrix Complex AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Moduli.Black (lapse lapseD)
open RNDirac (gamma)
open scoped Topology

def timeFlip(w:Spin→ℂ):Spin→ℂ:=gamma 4*ᵥw
def χ (H r:ℝ)(w:Spin→ℂ):Spin→ℂ:=
  (plus H r:ℂ) • w+(minus H r:ℂ) • timeFlip w
def dχ(L H r:ℝ)(w:Spin→ℂ):Spin→ℂ:=
  ((mass L/Real.sqrt (lapse L H r)*plus H r:ℝ):ℂ) • w+
  ((-mass L/Real.sqrt (lapse L H r)*minus H r:ℝ):ℂ) • timeFlip w

theorem radial_flip {w:Spin→ℂ}(hw:gamma 0*ᵥw=w):
    gamma 0*ᵥtimeFlip w= -timeFlip w:=by
  unfold timeFlip
  rw [Matrix.mulVec_mulVec,RNDirac.gamma_anti (by decide:(0:RNDirac.Ix)≠4),Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hw]

theorem actual_chiral_solution {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)
    (w:Spin→ℂ)(hw:gamma 0*ᵥw=w):
    ((Real.sqrt (lapse L H r):ℂ) • (gamma 0*ᵥdχ L H r w))-(mass L:ℂ) • χ H r w=0:=by
  unfold χ dχ
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_smul,hw,radial_flip hw,smul_neg]
  have F0:(Real.sqrt (lapse L H r):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (exterior_positive hl hh hr)).ne'
  push_cast
  have A:(Real.sqrt (lapse L H r):ℂ)*((mass L:ℂ)/(Real.sqrt (lapse L H r):ℂ)*(plus H r:ℂ))=(mass L:ℂ)*(plus H r:ℂ):=by field_simp [F0]
  have D:(Real.sqrt (lapse L H r):ℂ)*(-(mass L:ℂ)/(Real.sqrt (lapse L H r):ℂ)*(minus H r:ℂ))= -(mass L:ℂ)*(minus H r:ℂ):=by field_simp [F0]
  rw [A,D]
  module

theorem actual_chiral_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(w:Spin→ℂ)(j:Spin):
    HasDerivAt (fun t=>χ H t w j) (dχ L H r w j) r:=by
  exact (((plus_jet hl hh hr).ofReal_comp).mul_const (w j)).add
    (((minus_jet hl hh hr).ofReal_comp).mul_const (timeFlip w j))

def ψ(L H r:ℝ)(w:Spin→ℂ):Spin→ℂ:=(rescale L H r:ℂ) • χ H r w
def dψ(L H r:ℝ)(w:Spin→ℂ):Spin→ℂ:=
  ((((-3/(2*r)-lapseD L H r/(4*lapse L H r))*rescale L H r:ℝ):ℂ)) • χ H r w+
    (rescale L H r:ℂ) • dχ L H r w

theorem actual_spinor_jet {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(w:Spin→ℂ)(j:Spin):
    HasDerivAt (fun t=>ψ L H t w j) (dψ L H r w j) r:=
  ((rescale_jet hl hh hr).ofReal_comp).mul (actual_chiral_jet hl hh hr w j)

theorem actual_original_static {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)
    (w:Spin→ℂ)(hw:gamma 0*ᵥw=w):
    rawRadial L (lapse L H r) r (lapseD L H r) (mass L) (ψ L H r w)
      (fun j=>deriv (fun t=>ψ L H t w j) r)=0:=by
  have E:(fun j=>deriv (fun t=>ψ L H t w j) r)=dψ L H r w:=by
    funext j;exact (actual_spinor_jet hl hh hr w j).deriv
  rw [E]
  unfold ψ dψ
  rw [rescaled_operator hl hh hr,actual_chiral_solution hl hh hr w hw,smul_zero]

theorem B_w {w:Spin→ℂ}(hw:gamma 0*ᵥw=w):
    B*ᵥw= -timeFlip w ∧ B*ᵥtimeFlip w= -w:=by
  constructor
  · unfold B;rw [←Matrix.mulVec_mulVec];exact radial_flip hw
  · unfold B timeFlip
    rw [Matrix.mulVec_mulVec]
    -- regroup the second time gamma
    rw [mul_assoc,time_sq,mul_neg,mul_one,Matrix.neg_mulVec,hw]

theorem projections_of_χ {w:Spin→ℂ}(hw:gamma 0*ᵥw=w)(H r:ℝ):
    bp*ᵥχ H r w=(((plus H r-minus H r:ℝ):ℂ)/2) • (w-timeFlip w) ∧
    bm*ᵥχ H r w=(((plus H r+minus H r:ℝ):ℂ)/2) • (w+timeFlip w):=by
  obtain ⟨A,C⟩:=B_w hw
  unfold bp bm χ
  simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,A,C,smul_neg,smul_add,smul_sub,smul_smul]
  push_cast
  constructor <;>module

def regularSpinor (L H r:ℝ)(w:Spin→ℂ):Spin→ℂ:=
  boost (fourth (lapse L H r):ℂ)*ᵥψ L H r w

theorem regular_spinor_actual {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)
    (w:Spin→ℂ)(hw:gamma 0*ᵥw=w):
    regularSpinor L H r w=
      ((outer L r*(plus H r-minus H r)/(2*Real.sqrt (lapse L H r)):ℝ):ℂ) • (w-timeFlip w)+
      ((outer L r*(plus H r+minus H r)/2:ℝ):ℂ) • (w+timeFlip w):=by
  have hf:=exterior_positive hl hh hr
  have S:0<fourth (lapse L H r):=fourth_pos hf
  have E:((fourth (lapse L H r):ℂ)^2)=Real.sqrt (lapse L H r):=by
    exact_mod_cast (Real.sq_sqrt (Real.sqrt_nonneg (lapse L H r)))
  unfold regularSpinor ψ boost
  rw [Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    (projections_of_χ hw H r).1,(projections_of_χ hw H r).2]
  simp only [smul_add,smul_smul]
  unfold rescale
  push_cast
  have T:(fourth (lapse L H r):ℂ)≠0:=ofReal_ne_zero.mpr S.ne'
  have U:(Real.sqrt (lapse L H r):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hf).ne'
  have C1: (outer L r:ℂ)/(fourth (lapse L H r):ℂ)*
      ((fourth (lapse L H r):ℂ)⁻¹*(((plus H r:ℂ)-(minus H r:ℂ))/2))=
      (outer L r:ℂ)*((plus H r:ℂ)-(minus H r:ℂ))/(2*(Real.sqrt (lapse L H r):ℂ)):=by
    field_simp [T,U]
    rw [←E]
    ring
  have C2: (outer L r:ℂ)/(fourth (lapse L H r):ℂ)*
      ((fourth (lapse L H r):ℂ)*(((plus H r:ℂ)+(minus H r:ℂ))/2))=
      (outer L r:ℂ)*((plus H r:ℂ)+(minus H r:ℂ))/2:=by
    field_simp [T]
  rw [C1,C2]

theorem regular_horizon {L H:ℝ}(hl:0<L)(hh:0<H)(w:Spin→ℂ)(hw:gamma 0*ᵥw=w)(j:Spin):
    Tendsto (fun r=>regularSpinor L H r w j) (𝓝[>] H)
      (𝓝 ((((outer L H*(3*L/(4*H)):ℝ):ℂ)*(w j-timeFlip w j))+
        (outer L H:ℂ)*(w j+timeFlip w j))) :=by
  have A:ContinuousAt (outer L) H:=by unfold outer;fun_prop (disch:=exact hh.ne')
  have t:Tendsto (outer L) (𝓝[>] H) (𝓝 (outer L H)):=A.tendsto.mono_left nhdsWithin_le_nhds
  have C:ContinuousAt (plus H) H:=by unfold plus base fourth disc;fun_prop
  have U:Tendsto (plus H) (𝓝[>] H) (𝓝 1):=by
    rw [←(horizon_values hh).2.1];exact C.tendsto.mono_left nhdsWithin_le_nhds
  have V:Tendsto (minus H) (𝓝[>] H) (𝓝 1):=by
    unfold minus;simpa using U.inv₀ one_ne_zero
  have P:Tendsto (fun r=>outer L r*((plus H r-minus H r)/Real.sqrt (lapse L H r))/2)
      (𝓝[>] H) (𝓝 (outer L H*(3*L/(4*H)))):=by
    convert (t.mul (horizon_difference hl hh)).div_const 2 using 1
    ring
  have M:Tendsto (fun r=>outer L r*(plus H r+minus H r)/2) (𝓝[>] H) (𝓝 (outer L H)):=by
    convert (t.mul (U.add V)).div_const 2 using 1
    ring
  have W:=((Complex.continuous_ofReal.tendsto _).comp P).mul_const (w j-timeFlip w j)
  have Z:=((Complex.continuous_ofReal.tendsto _).comp M).mul_const (w j+timeFlip w j)
  apply (W.add Z).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:H<r)
  rw [regular_spinor_actual hl hh hr w hw]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply]
  congr 2 <;>push_cast <;>ring

#print axioms actual_chiral_solution
#print axioms actual_original_static
#print axioms regular_spinor_actual
#print axioms regular_horizon
end AdS5CFT4.Gauge.ThermalDilatino
