import AdS5CFT4.Localization.WilsonBoundaryPhysicalPhase
import AdS5CFT4.Localization.CurvatureWeakExp
import AdS5CFT4.Localization.WilsonBoundaryWeakWeight
/-! The actual real-circle weak coefficient of the original
log sinhc source: use the convergent entire exponential tail
and true logarithmic divided difference, never formal
expansion of a singular ratio. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z)
open CurvatureWeakJet (expTail expTail_cont actual_exp)
local notation "posZero" => 𝓝[>] (0:ℝ)

def realTail(v:ℝ):ℝ:=(expTail (v:ℂ)).re
def sinhcJet(v:ℝ):ℝ:=(realTail v+realTail (-v))/2
def logJet(v:ℝ):ℝ:=sinhcJet v*dslope Real.log 1 (BoundaryFlavor.sinhc v)

lemma realTail_cont:Continuous realTail:=Complex.continuous_re.comp (expTail_cont.comp Complex.continuous_ofReal)
lemma realTail_zero:realTail 0=1/6:=by
  unfold realTail expTail
  rw [Complex.ofReal_zero,tsum_eq_single 0]
  · norm_num
  · intro n N
    simp [N]

lemma realExp_exact(v:ℝ):Real.exp v=1+v+v^2/2+v^3*realTail v:=by
  have E:Complex.exp (v:ℂ)=((1+v+v^2/2:ℝ):ℂ)+((v^3:ℝ):ℂ)*expTail (v:ℂ):=by
    rw [actual_exp]
    push_cast
    ring
  rw [←Complex.ofReal_exp] at E
  have J:=congrArg Complex.re E
  simpa only [Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,realTail] using J

lemma sinhc_exact(v:ℝ):BoundaryFlavor.sinhc v=1+v^2*sinhcJet v:=by
  by_cases V:v=0
  · subst v;simp [BoundaryFlavor.sinhc_zero]
  · rw [BoundaryFlavor.sinhc,if_neg V,Real.sinh_eq,realExp_exact v,realExp_exact (-v)]
    unfold sinhcJet
    field_simp [V]
    ring

lemma sinhcJet_zero:sinhcJet 0=1/6:=by simp [sinhcJet,realTail_zero] <;>norm_num
lemma sinhcJet_cont:Continuous sinhcJet:=((realTail_cont.add (realTail_cont.comp continuous_neg))).div_const _

lemma logJet_cont0:ContinuousAt logJet 0:=by
  have H:ContinuousAt (dslope Real.log 1) 1:=continuousAt_dslope_same.mpr (Real.differentiableAt_log (by norm_num))
  unfold logJet
  apply sinhcJet_cont.continuousAt.mul
  have C:ContinuousAt (dslope Real.log 1) (BoundaryFlavor.sinhc 0):=by rw [BoundaryFlavor.sinhc_zero];exact H
  exact C.comp sinhc_cont.continuousAt

lemma logJet_zero:logJet 0=1/6:=by
  unfold logJet
  rw [sinhcJet_zero,BoundaryFlavor.sinhc_zero,dslope_same,Real.deriv_log,one_div,inv_one,mul_one]

lemma log_exact(v:ℝ):Real.log (BoundaryFlavor.sinhc v)=v^2*logJet v:=by
  have H:BoundaryFlavor.sinhc v-1=v^2*sinhcJet v:=by rw [sinhc_exact];ring
  unfold logJet
  rw [←mul_assoc,←H]
  by_cases Z:BoundaryFlavor.sinhc v=1
  · simp [Z]
  · rw [dslope_of_ne _ Z,slope,smul_eq_mul,Real.log_one,vsub_eq_sub,sub_zero]
    field_simp [sub_ne_zero.mpr Z]

def weakWeight(g t:ℝ):ℝ:=logReal g t/g^2
def weakLimit(t:ℝ):ℝ:=8*π^2/3*((z t).re)^2

lemma weak_weight_exact{g:ℝ}(G:0<g)(t:ℝ):
    weakWeight g t=(4*π*(z t).re)^2*logJet (g*(4*π*(z t).re)):=by
  unfold weakWeight logReal
  rw [w_re_z,show 2*π*g*(2*(z t).re)=g*(4*π*(z t).re) by ring,log_exact,mul_pow]
  field_simp [G.ne']

lemma weakWeight_point(t:ℝ):Tendsto (fun g=>weakWeight g t) posZero (𝓝 (weakLimit t)):=by
  have D:Tendsto (fun g:ℝ=>g) posZero (𝓝 0):=nhdsWithin_le_nhds
  have U:=D.mul_const (4*π*(z t).re)
  rw [zero_mul] at U
  have H:=logJet_cont0.tendsto.comp U
  rw [logJet_zero] at H
  have J:=H.const_mul ((4*π*(z t).re)^2)
  rw [show (4*π*(z t).re)^2*(1/6)=weakLimit t by unfold weakLimit;ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  exact (weak_weight_exact G t).symm

lemma weakWeight_bound{g:ℝ}(G:0<g)(t:ℝ):|weakWeight g t|≤8*π^2:=by
  have H:=L_quad g t
  rw [L,Complex.norm_real,Real.norm_eq_abs] at H
  unfold weakWeight
  rw [abs_div,abs_of_pos (sq_pos_of_pos G),div_le_iff₀ (sq_pos_of_pos G)]
  exact H

#print axioms sinhc_exact
#print axioms log_exact
#print axioms weakWeight_point
end AdS5CFT4.Localization.BoundaryDressing
