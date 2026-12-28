import AdS5CFT4.Protected.DilatinoBreathingMass
import AdS5CFT4.Moduli.D3VolumeWarpEH
import AdS5CFT4.Moduli.D3VolumeWarpReduction
/-! Genuine breathing-mode mass variation of the two selected
physical KK spinor towers. The normalization of both the radial
spinor rescaling and the canonical real breathing scalar is
calibrated independently from the actual warped ten-dimensional
metric determinant and Einstein kinetic coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Breathing
open Matrix Real AdS5CFT4.Moduli.VolumeWarp AdS5CFT4.SUSY.IIBSpin

def spinScale(U:ℝ):ℝ:=exp (5*U/6)

theorem canonical_kinetic_measure{L:ℝ}(hL:0<L)(U:ℝ)(G:AdS5CFT4.Moduli.Metric5):
 warpedProductDensity L U G*extScale U*(spinScale U)^2=L^5*sqrt |G.det|:=by
 rw [actual_volume_density hL]
 unfold extScale spinScale
 have E:exp (-10*U/3)*exp (5*U/3)*(exp (5*U/6))^2=1:=by
  rw [←exp_natCast_mul,←exp_add,←exp_add]
  have H:(-10*U/3+5*U/3)+(2:ℕ)*(5*U/6)=0:=by push_cast;ring
  rw [H,exp_zero]
 linear_combination (L^5*sqrt |G.det|)*E

theorem radial_scale_jet{U:ℝ→ℝ}{r Up:ℝ}(hU:HasDerivAt U Up r):
 HasDerivAt (fun t=>spinScale (U t)) ((5*Up/6)*spinScale (U r)) r:=by
 unfold spinScale
 exact ((hU.const_mul 5).div_const 6).exp.congr_deriv (by ring)

/-- Real and imaginary components of the physical spinor each have
this literal real radial derivative. -/
theorem radial_spin_jet{U v:ℝ→ℝ}{r Up vp:ℝ}
 (hU:HasDerivAt U Up r)(hv:HasDerivAt v vp r):
 HasDerivAt (fun t=>spinScale (U t)*v t)
 ((5*Up/6*spinScale (U r))*v r+spinScale (U r)*vp) r:=(radial_scale_jet hU).mul hv

lemma internal_mass_d(L U:ℝ):HasDerivAt (internalMass L) ((-8/3)*internalMass L U) U:=by
 unfold internalMass
 convert ((((hasDerivAt_id U).const_mul (-8)).div_const 3).exp).div_const L using 1 <;>simp <;>ring
lemma flux_mass_d(L U:ℝ):HasDerivAt (fluxMass L) ((-20/3)*fluxMass L U) U:=by
 unfold fluxMass
 convert ((((hasDerivAt_id U).const_mul (-20)).div_const 3).exp).div_const L using 1 <;>simp <;>ring

theorem light_mass_d(k:ℕ)(L U:ℝ):
 HasDerivAt (lightMassAt k L) ((-8/3)*((k:ℝ)+5/2)*internalMass L U+(20/3)*fluxMass L U) U:=by
 unfold lightMassAt
 convert ((internal_mass_d L U).const_mul ((k:ℝ)+5/2)).sub (flux_mass_d L U) using 1 <;>ring

theorem heavy_mass_d(k:ℕ)(L U:ℝ):
 HasDerivAt (heavyMassAt k L) ((8/3)*((k:ℝ)+5/2)*internalMass L U+(20/3)*fluxMass L U) U:=by
 unfold heavyMassAt
 convert ((internal_mass_d L U).const_mul (-((k:ℝ)+5/2))).sub (flux_mass_d L U) using 1 <;>ring

theorem true_vacuum_masses(k:ℕ)(L:ℝ):
 lightMassAt k L 0=lightMass k L∧heavyMassAt k L 0=heavyMass k L:=by
 unfold lightMassAt heavyMassAt lightMass heavyMass internalMass fluxMass
 norm_num
 constructor <;>ring

theorem true_linear_mass_vertices(k:ℕ)(L:ℝ):
 deriv (lightMassAt k L) 0= -8*(k:ℝ)/(3*L)∧
 deriv (heavyMassAt k L) 0=8*((k:ℝ)+5)/(3*L):=by
 rw [(light_mass_d k L 0).deriv,(heavy_mass_d k L 0).deriv]
 unfold internalMass fluxMass
 norm_num
 constructor <;>ring

theorem light_seed_zero(L:ℝ):deriv (lightMassAt 0 L) 0=0:=by
 rw [(true_linear_mass_vertices 0 L).1]
 simp

theorem light_seed_second(L:ℝ):
 deriv (deriv (lightMassAt 0 L)) 0= -(80/3)/L:=by
 have H:(deriv (lightMassAt 0 L))=fun U=>(-8/3:ℝ)*(5/2)*internalMass L U+(20/3)*fluxMass L U:=by
   funext U;rw [(light_mass_d 0 L U).deriv];norm_num
 rw [H]
 have Q:=((internal_mass_d L 0).const_mul ((-8/3:ℝ)*(5/2))).add ((flux_mass_d L 0).const_mul (20/3))
 change HasDerivAt (fun U=> (-8/3:ℝ)*(5/2)*internalMass L U+(20/3)*fluxMass L U) _ 0 at Q
 rw [Q.deriv]
 unfold internalMass fluxMass
 norm_num
 ring

def canonicalLight(k:ℕ)(L phi:ℝ):ℝ:=lightMassAt k L (phi/canonicalScale)
def canonicalHeavy(k:ℕ)(L phi:ℝ):ℝ:=heavyMassAt k L (phi/canonicalScale)

theorem canonical_linear_vertices(k:ℕ)(L:ℝ):
 deriv (canonicalLight k L) 0= -8*(k:ℝ)/(3*L*canonicalScale)∧
 deriv (canonicalHeavy k L) 0=8*((k:ℝ)+5)/(3*L*canonicalScale):=by
 have H:HasDerivAt (fun phi:ℝ=>phi/canonicalScale) (1/canonicalScale) 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).div_const canonicalScale
 have I:HasDerivAt (fun phi:ℝ=>internalMass L (phi/canonicalScale)) ((-8/3)/(L*canonicalScale)) 0:=by
   convert ((H.const_mul (-8/3)).exp).div_const L using 1
   · funext x;unfold internalMass;rw [show -8*(x/canonicalScale)/3=(-8/3)*(x/canonicalScale) by ring]
   · simp [div_eq_mul_inv,_root_.mul_inv_rev] <;>ring
 have F:HasDerivAt (fun phi:ℝ=>fluxMass L (phi/canonicalScale)) ((-20/3)/(L*canonicalScale)) 0:=by
   convert ((H.const_mul (-20/3)).exp).div_const L using 1
   · funext x;unfold fluxMass;rw [show -20*(x/canonicalScale)/3=(-20/3)*(x/canonicalScale) by ring]
   · simp [div_eq_mul_inv,_root_.mul_inv_rev] <;>ring
 have A:= (I.const_mul ((k:ℝ)+5/2)).sub F
 have B:= (I.const_mul (-((k:ℝ)+5/2))).sub F
 change HasDerivAt (canonicalLight k L) _ 0 at A
 change HasDerivAt (canonicalHeavy k L) _ 0 at B
 rw [A.deriv,B.deriv]
 constructor <;>simp [div_eq_mul_inv,_root_.mul_inv_rev] <;>ring

#print axioms canonical_kinetic_measure
#print axioms radial_spin_jet
#print axioms true_linear_mass_vertices
#print axioms light_seed_zero
#print axioms light_seed_second
#print axioms canonical_linear_vertices
end AdS5CFT4.Protected.Dilatino.Breathing
