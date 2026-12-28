import AdS5CFT4.SUSY.ThermalTripleInverse
import AdS5CFT4.SUSY.RadialSpectralMoments
/-! Explicit stronger hot reference for complex two-time continuation.
A reference at β'<β leaves a true margin for both complex time
coordinates around the equal-separation thermal contour. The
bound damps the TOTAL three state energy, controlling arbitrary
signed phase-sensitive transition moments, without unsmeared
endpoint convergence. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Complex Filter Set BigOperators
open scoped Topology
open AdS5CFT4.SUSY.RadialDuhamel (smearSource actual_smeared_source_read)

structure AnalyticData where
  base:Data
  hot:ℝ
  hot_pos:0<hot
  hot_lt:hot<base.beta
  hotA:reference base.energy hot base.A
  hotB:reference base.energy hot base.B
  hotC:reference base.energy hot base.C

def margin(d:AnalyticData):ℝ:=(d.base.beta-d.hot)/12

lemma margin_pos(d:AnalyticData):0<margin d:=by unfold margin;linarith [d.hot_lt]

def totalEnergy(d:Data)(p:Triple):ℝ:=d.energy p.1+d.energy p.2.1+d.energy p.2.2

lemma totalEnergy_nonneg(d:Data)(p:Triple):0≤totalEnergy d p:=by
  unfold totalEnergy
  positivity [d.nonnegative p.1,d.nonnegative p.2.1,d.nonnegative p.2.2]

lemma gap1_bounded(d:Data)(p:Triple):|gap1 d p|≤totalEnergy d p:=by
  unfold gap1 totalEnergy
  apply abs_le.mpr
  constructor <;> linarith [d.nonnegative p.1,d.nonnegative p.2.1,d.nonnegative p.2.2]

lemma gap2_bounded(d:Data)(p:Triple):|gap2 d p|≤totalEnergy d p:=by
  unfold gap2 totalEnergy
  apply abs_le.mpr
  constructor <;> linarith [d.nonnegative p.1,d.nonnegative p.2.1,d.nonnegative p.2.2]

def hotWeight(d:AnalyticData)(p:Triple):ℂ:=
  cycle (smearSource d.base.energy (d.hot/6) d.base.A)
    (smearSource d.base.energy (d.hot/6) d.base.B)
    (smearSource d.base.energy (d.hot/6) d.base.C) p/(partition d.base:ℂ)

theorem actual_hot_summability(d:AnalyticData):Summable (fun p=>‖hotWeight d p‖):=by
  unfold hotWeight
  simp_rw [norm_div]
  apply Summable.div_const
  exact actual_triple_abs_summable _ _ _
    (actual_smear_reference _ d.base.nonnegative _ d.hot_pos _ d.hotA)
    (actual_smear_reference _ d.base.nonnegative _ d.hot_pos _ d.hotB)
    (actual_smear_reference _ d.base.nonnegative _ d.hot_pos _ d.hotC)

lemma actual_hot_read(d:AnalyticData)(p:Triple):
    hotWeight d p=(Real.exp (-(d.hot/3)*totalEnergy d.base p):ℂ)*
      cycle d.base.A d.base.B d.base.C p/(partition d.base:ℂ):=by
  unfold hotWeight cycle totalEnergy
  simp_rw [actual_smeared_source_read]
  have E:(Real.exp (-(d.hot/6)*(d.base.energy p.1+d.base.energy p.2.1)):ℂ)*
      (Real.exp (-(d.hot/6)*(d.base.energy p.2.1+d.base.energy p.2.2)):ℂ)*
      (Real.exp (-(d.hot/6)*(d.base.energy p.2.2+d.base.energy p.1)):ℂ)=
      (Real.exp (-(d.hot/3)*(d.base.energy p.1+d.base.energy p.2.1+d.base.energy p.2.2)):ℂ):=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add]
    congr 2;ring
  rw [←E]
  ring

lemma actual_weight_damping(d:AnalyticData)(p:Triple):
    weight d.base p=(Real.exp (-4*margin d*totalEnergy d.base p):ℂ)*hotWeight d p:=by
  rw [actual_weight_read,actual_hot_read,totalEnergy]
  have E:Real.exp (-4*margin d*(d.base.energy p.1+d.base.energy p.2.1+d.base.energy p.2.2))*
      Real.exp (-(d.hot/3)*(d.base.energy p.1+d.base.energy p.2.1+d.base.energy p.2.2))=
      Real.exp (-(d.base.beta/3)*(d.base.energy p.1+d.base.energy p.2.1+d.base.energy p.2.2)):=by
    rw [←Real.exp_add,margin]
    congr 1;ring
  rw [←mul_div_assoc,←mul_assoc,←Complex.ofReal_mul,E]

def complexPhase(ω:ℝ)(z:ℂ):ℂ:=Complex.exp (-I*(ω:ℂ)*z)
def complexCell(d:Data)(p:Triple)(z w:ℂ):ℂ:=
  weight d p*complexPhase (gap1 d p) z*complexPhase (gap2 d p) w

lemma phase_norm(ω:ℝ)(z:ℂ):‖complexPhase ω z‖=Real.exp (ω*z.im):=by
  unfold complexPhase
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

def tubeStrip(η:ℝ):Set ℂ:={z|-η<z.im ∧ z.im<η}

lemma strip_im_le(η:ℝ)(z:ℂ)(h:z∈tubeStrip η):|z.im|≤η:=by
  exact (abs_lt.mpr h).le

theorem actual_complex_bound(d:AnalyticData)(p:Triple)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    ‖complexCell d.base p z w‖≤‖hotWeight d p‖*Real.exp (-2*margin d*totalEnergy d.base p):=by
  unfold complexCell
  rw [norm_mul,norm_mul,phase_norm,phase_norm,actual_weight_damping,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have G1:gap1 d.base p*z.im≤margin d*totalEnergy d.base p:=by
    calc
      _≤|gap1 d.base p*z.im|:=le_abs_self _
      _=|gap1 d.base p| * |z.im|:=abs_mul _ _
      _≤totalEnergy d.base p*margin d:=
        mul_le_mul (gap1_bounded d.base p) (strip_im_le _ _ hz) (abs_nonneg _) (totalEnergy_nonneg d.base p)
      _=_:=mul_comm _ _
  have G2:gap2 d.base p*w.im≤margin d*totalEnergy d.base p:=by
    calc
      _≤|gap2 d.base p*w.im|:=le_abs_self _
      _=|gap2 d.base p| * |w.im|:=abs_mul _ _
      _≤totalEnergy d.base p*margin d:=
        mul_le_mul (gap2_bounded d.base p) (strip_im_le _ _ hw) (abs_nonneg _) (totalEnergy_nonneg d.base p)
      _=_:=mul_comm _ _
  calc
    _=‖hotWeight d p‖*(Real.exp (-4*margin d*totalEnergy d.base p)*
        Real.exp (gap1 d.base p*z.im)*Real.exp (gap2 d.base p*w.im)):=by ring
    _=‖hotWeight d p‖*Real.exp (-4*margin d*totalEnergy d.base p+
        gap1 d.base p*z.im+gap2 d.base p*w.im):=by rw [Real.exp_add,Real.exp_add]
    _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)

lemma actual_complex_abs(d:AnalyticData)(z w:ℂ)
    (hz:z∈tubeStrip (margin d))(hw:w∈tubeStrip (margin d)):
    Summable (fun p=>‖complexCell d.base p z w‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (actual_hot_summability d)
  intro p
  exact (actual_complex_bound d p z w hz hw).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by nlinarith [margin_pos d,totalEnergy_nonneg d.base p])))

#print axioms actual_hot_summability
#print axioms actual_weight_damping
#print axioms actual_complex_bound
#print axioms actual_complex_abs
end AdS5CFT4.SUSY.ThermalTriple
