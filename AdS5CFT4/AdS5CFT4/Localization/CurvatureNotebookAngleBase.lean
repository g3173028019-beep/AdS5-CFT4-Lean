import AdS5CFT4.Localization.CurvatureNotebookCauchy
import AdS5CFT4.Localization.CurvatureWeakExp
import AdS5CFT4.Localization.CurvatureNotebookBesselJet
/-! Actual full tilted sinh generator normalized by the
positive zero-angle I1. The h=gφ dependence is an entire
exp(h v) factor. Its g→0 extension follows from a genuine
sinh power series and the exact Bessel normalization, not an
assumption of joint limit interchange. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet (expTail expTail_cont actual_exp)
open AdS5CFT4.Localization.CurvatureContour (shift_cont)
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS

def sinhRatio(z:ℂ):ℂ:=1+z^2*(expTail z+expTail (-z))/2
lemma sinhRatio_cont:Continuous sinhRatio:=by
  unfold sinhRatio
  have C:Continuous (fun z:ℂ=>expTail (-z)):=expTail_cont.comp continuous_neg
  exact continuous_const.add (((continuous_id.pow 2).mul (expTail_cont.add C)).div_const _)

theorem actual_sinh_ratio(z:ℂ):Complex.sinh z=z*sinhRatio z:=by
  unfold Complex.sinh sinhRatio
  rw [actual_exp z,actual_exp (-z)]
  ring

def innerU(s:ℝ):ℂ:=inner s+(inner s)⁻¹
def innerJ(s:ℝ):ℂ:=inner s-(inner s)⁻¹
def tiltV(s:ℝ):ℂ:= -2*innerJ s
lemma innerU_cont:Continuous innerU:=inner_cont.add (inner_cont.inv₀ inner_ne)
lemma innerJ_cont:Continuous innerJ:=inner_cont.sub (inner_cont.inv₀ inner_ne)
lemma tiltV_cont:Continuous tiltV:=innerJ_cont.const_mul _

def baseNormalized(g s:ℝ):ℂ:=
  innerU s*sinhRatio (2*π*(g:ℂ)*innerU s)/(shiftBessel 1 (arg g 0):ℂ)

lemma zeroAngle_arg(g:ℝ):0≤arg g 0:=by unfold arg D;norm_num;positivity
lemma base_den_ne(g:ℝ):(shiftBessel 1 (arg g 0):ℂ)≠0:=
  Complex.ofReal_ne_zero.mpr (shift_positive 1 (zeroAngle_arg g)).ne'

lemma baseNormalized_cont:Continuous (fun p:ℝ×ℝ=>baseNormalized p.1 p.2):=by
  unfold baseNormalized
  have A:=innerU_cont.comp (continuous_snd:Continuous (Prod.snd:ℝ×ℝ→ℝ))
  have G:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)):=Complex.continuous_ofReal.comp continuous_fst
  have U:Continuous (fun p:ℝ×ℝ=>arg p.1 0):=by unfold arg D;fun_prop
  have B:Continuous (fun p:ℝ×ℝ=>(shiftBessel 1 (arg p.1 0):ℂ)):=
    Complex.continuous_ofReal.comp ((shift_cont 1).comp U)
  exact (A.mul (sinhRatio_cont.comp ((G.const_mul (2*π)).mul A))).div₀ B
    (fun p=>base_den_ne p.1)

lemma baseNormalized_zero(s:ℝ):baseNormalized 0 s=innerU s:=by
  unfold baseNormalized arg
  simp [sinhRatio,shift_at_zero]

lemma physical_base_bind(g s:ℝ)(G:0<g):
    baseNormalized g s=sinhGenerator g 0 (inner s)/(sourceI 1 g 0:ℂ):=by
  have H:|(0:ℝ)|<π:=by simp [Real.pi_pos]
  unfold baseNormalized sinhGenerator
  rw [actual_sinh_ratio,actual_tilted_Bessel _ _ _ H,normalization1]
  unfold innerU
  push_cast
  norm_num
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Real.pi_ne_zero,base_den_ne g]

-- h is the actual finite-g angle parameter. For every
-- nonzero coupling this is the literal original source.
def angleGen(g h s:ℝ):ℂ:=baseNormalized g s*Complex.exp ((h:ℂ)*tiltV s)

theorem actual_angle_gen(g h s:ℝ)(G:0<g):
    angleGen g h s=sinhGenerator g (h/g) (inner s)/(sourceI 1 g 0:ℂ):=by
  unfold angleGen
  rw [physical_base_bind g s G]
  unfold sinhGenerator tiltV innerJ
  have E:(h:ℂ)*(-2*(inner s-(inner s)⁻¹))=
      -2*(g:ℂ)*((h/g:ℝ):ℂ)*(inner s-(inner s)⁻¹):=by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr G.ne']
  rw [E]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  ring

lemma angleGen_cont(g h:ℝ):Continuous (angleGen g h):=
  ((baseNormalized_cont.comp (continuous_const.prodMk continuous_id))).mul
    ((tiltV_cont.const_mul _).cexp)

#print axioms actual_sinh_ratio
#print axioms actual_angle_gen
end AdS5CFT4.Localization.CurvatureNotebookBessel
