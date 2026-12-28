import AdS5CFT4.SUSY.BRREndpointLogMass
import AdS5CFT4.SUSY.BRRCrossedLongDDisc
/-! Actual fixed-first-coordinate collinear inversion endpoint atom.
The physical crossed long shifted block has half-twist 3+p, p>0.
The positive radial comparison at b<a, c=ρ(b), gives r^(3+p)
suppression; the original crossed BRR factor r^−4 leaves
r^(p−1). The actual Gauss inversion seed contributes at most one
logarithm. Crucially the true dDisc phase is 2sin²(πp). -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter MarginalSpin PositiveLightcone PositiveCrossing Blocks
open scoped Topology Classical

def endpointExponent(d:PrimaryDatum):ℝ:=(d.dim-(d.spin:ℝ))/2-3
lemma actual_endpoint_exponent_pos(d:PrimaryDatum)(W:(d.spin:ℝ)+6<d.dim):0<endpointExponent d:=by
  unfold endpointExponent;linarith

lemma actual_endpoint_phase_read(d:PrimaryDatum):brRPhase d=endpointPhase (endpointExponent d):=by
  unfold brRPhase endpointPhase endpointExponent
  have E:π*((d.dim-(d.spin:ℝ))/2-3)=π*((d.dim-4-(d.spin:ℝ))/2-2)+π:=by ring
  rw [E,Real.sin_add_pi,neg_sq]

lemma actual_single_primary_summable{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))(i:ι):
    InteriorSummable (primaryMode (d i)):=by
  intro x X y Y
  have E:=((summable_prod_of_nonneg (lcCell_nonneg (allModes d) (physical_modes_positive d) x y X Y)).mp
    (S x X y Y)).1 i
  exact E

theorem actual_endpoint_primary_bound(d:PrimaryDatum)(S:InteriorSummable (primaryMode d))
    (a b r:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(R:r∈Ioo 0 (rho b))(W:(d.spin:ℝ)+6<d.dim):
    primaryBlock d r a≤(r/rho b)^(3+endpointExponent d)*primaryBlock d b a:=by
  have C:0<rho b:=radial_pos B.1 B.2
  have RB:r≤b:=(R.2.le.trans (radial_le_source B))
  have X:r∈UnitOpen:=⟨R.1,RB.trans_lt B.2⟩
  have H:0<endpointExponent d:=actual_endpoint_exponent_pos d W
  have K:∀p,(primaryMode d p).weight≠0→3+endpointExponent d≤(primaryMode d p).left:=by
    intro p N
    have E:=(actual_mode_twist d p N).1
    unfold endpointExponent;linarith
  have E:=actual_left_comparison (primaryMode d) (primary_mode_nonneg d) S (3+endpointExponent d) K r b a X B A RB
  have F:(rho r/rho b)^(3+endpointExponent d)≤(r/rho b)^(3+endpointExponent d):=
    rpow_le_rpow (div_nonneg (radial_pos X.1 X.2).le C.le)
      (div_le_div_of_nonneg_right (radial_le_source X) C.le) (by positivity)
  exact E.trans (mul_le_mul_of_nonneg_right F (primaryBlock_nonneg d b a B A))

def endpointKernel(h r:ℝ):ℝ:=lcRealSeed h (1-r)/(1-r)^2

lemma actual_endpoint_kernel_nonneg(h r:ℝ)(H:0<h)(R:r∈UnitOpen):0≤endpointKernel h r:=
  div_nonneg (actual_lc_seed_pos h (1-r) H (one_sub_inside R)).le (sq_nonneg _)

lemma actual_endpoint_kernel_bound(h c r:ℝ)(H:0<h)(C:c∈UnitOpen)(R:r∈Ioo 0 c):
    endpointKernel h r≤realGaussBound h/(1-c)^3*(-Real.log r):=by
  have X:r∈UnitOpen:=⟨R.1,R.2.trans C.2⟩
  have P:0<1-r:=sub_pos.mpr X.2
  have B:0<1-c:=sub_pos.mpr C.2
  have E:‖seed 0 0 (h:ℂ) ((1-r:ℝ):ℂ)‖=lcRealSeed h (1-r):=by
    rw [←actual_lc_seed h (1-r) H (one_sub_inside X),Complex.norm_real,Real.norm_of_nonneg
      (actual_lc_seed_pos h (1-r) H (one_sub_inside X)).le]
  have J:=actual_seed_log_bound h (1-r) H (one_sub_inside X)
  rw [E,show (1:ℝ)-(1-r)=r by ring] at J
  have L:0≤realGaussBound h*(-Real.log r):=mul_nonneg (realGaussBound_pos H).le
    (neg_nonneg.mpr (Real.log_nonpos X.1.le X.2.le))
  unfold endpointKernel
  calc
    _≤(realGaussBound h*((-Real.log r)/(1-r)))/(1-r)^2:=div_le_div_of_nonneg_right J (sq_nonneg _)
    _=realGaussBound h*(-Real.log r)/(1-r)^3:=by field_simp [P.ne'] <;>ring
    _≤realGaussBound h*(-Real.log r)/(1-c)^3:=div_le_div_of_nonneg_left L (pow_pos B _) (pow_le_pow_left₀ B.le (by linarith [R.2]) _)
    _=_:=by ring

def endpointConst(h a c:ℝ):ℝ:=((1-a)/a)^4*realGaussBound h/(1-c)^3/c^3

def endpointAtom(d:PrimaryDatum)(h a r:ℝ):ℝ:=
  brRFactor a r*brRPhase d*primaryBlock d r a*endpointKernel h r

lemma actual_endpoint_atom_nonneg(d:PrimaryDatum)(h a r:ℝ)(H:0<h)(A:a∈UnitOpen)(R:r∈UnitOpen):
    0≤endpointAtom d h a r:=by
  unfold endpointAtom
  exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold brRFactor;positivity) (actual_brRPhase_nonneg d))
    (primaryBlock_nonneg d r a R A)) (actual_endpoint_kernel_nonneg h r H R)

theorem actual_endpoint_atom_bound(d:PrimaryDatum)(S:InteriorSummable (primaryMode d))
    (h a b r:ℝ)(H:0<h)(A:a∈UnitOpen)(B:b∈UnitOpen)(R:r∈Ioo 0 (rho b))(W:(d.spin:ℝ)+6<d.dim):
    endpointAtom d h a r≤endpointConst h a (rho b)*primaryBlock d b a*
      (endpointPhase (endpointExponent d)*endpointLogWeight (endpointExponent d) (rho b) r):=by
  let c:=rho b
  let p:=endpointExponent d
  have C:c∈UnitOpen:=⟨radial_pos B.1 B.2,(radial_le_source B).trans_lt B.2⟩
  have X:r∈UnitOpen:=⟨R.1,R.2.trans C.2⟩
  have E:brRFactor a r≤((1-a)/a)^4/r^4:=by
    unfold brRFactor
    have J:(1-r)/r≤1/r:=div_le_div_of_nonneg_right (by linarith [X.1]) X.1.le
    have N:0≤(1-r)/r:=div_nonneg (sub_nonneg.mpr X.2.le) X.1.le
    calc
      _≤((1-a)/a)^4*(1/r)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N J _) (by positivity)
      _=_:=by ring
  have U:=actual_endpoint_primary_bound d S a b r A B R W
  have V:=actual_endpoint_kernel_bound h c r H C R
  have F:0≤primaryBlock d b a:=primaryBlock_nonneg d b a B A
  have G:0≤(r/c)^(3+p)*primaryBlock d b a:=mul_nonneg (rpow_nonneg (div_nonneg X.1.le C.1.le) _) F
  have J:0≤brRFactor a r:=by unfold brRFactor;positivity
  have K:0≤brRPhase d:=actual_brRPhase_nonneg d
  have L:0≤((1-a)/a)^4/r^4:=by positivity
  unfold endpointAtom
  calc
    _≤(((1-a)/a)^4/r^4)*brRPhase d*((r/c)^(3+p)*primaryBlock d b a)*
        (realGaussBound h/(1-c)^3*(-Real.log r)):=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right E K) U (primaryBlock_nonneg d r a X A) (mul_nonneg L K))
        V (actual_endpoint_kernel_nonneg h r H X) (mul_nonneg (mul_nonneg L K) G)
    _=_:=by
      rw [actual_endpoint_phase_read]
      unfold endpointConst endpointLogWeight
      rw [rpow_add (div_pos X.1 C.1),show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,div_pow]
      dsimp only [c,p]
      field_simp [X.1.ne',A.1.ne',(radial_pos B.1 B.2).ne',show 1-rho b≠0 by linarith [C.2]]

#print axioms actual_endpoint_primary_bound
#print axioms actual_endpoint_kernel_bound
#print axioms actual_endpoint_atom_bound
end AdS5CFT4.SUSY.CrossedDO
