import AdS5CFT4.SUSY.MarginalShortResidueScalar
import AdS5CFT4.SUSY.MarginalSpinMeasuredRead
/-! Positive reflection spectral source near a shortening
wall. A bounded measured integrated family enforces O(g)
suppression of its parent OPE square whenever the actual
null-descendant projected coefficient is nonzero. The
physical boundedness hypothesis is explicit and independent
of the residue calculation; no full CFT coupling continuity
is assumed or inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter Set
open scoped Topology

def nullGround(a:ℝ)(l:ℕ):ℝ:=((4-a)/2)^2*scalarCoeff (nullPacket a l) 0
lemma wallGround_limit(a:ℝ){l:ℕ}(hl:0<l):
 Tendsto (fun g:ℝ=>2*g*scalarCoeff (longPacket a l g) 0) rightZero
   (𝓝 (nullGround a l)):=actual_angular_coeff_residue a hl 0

lemma actual_family_positive_ground(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1){C2:ℝ}(HC:0≤C2):
 4*π^4*C2*scalarCoeff d 0*r^(spinGap d 0)≤physicalAngularFamily d r C2:=by
 have H:=actual_measured_family_hasSum d hr hr1 C2
 rw [←H.tsum_eq]
 exact H.summable.le_tsum 0 (fun n _=>mul_nonneg (measuredLevel_nonneg d HC n) (rpow_nonneg hr.le _))

lemma wall_ground_radius_limit(a:ℝ)(l:ℕ){r:ℝ}(hr:0<r):
 Tendsto (fun g:ℝ=>r^(spinGap (longPacket a l g) 0))
    rightZero (𝓝 (r^((2*(l:ℝ)+2)-a))) :=by
 have C:ContinuousAt (fun t:ℝ=>r^(2*(l:ℝ)+2+2*t-a)) 0:=
    (Real.continuousAt_const_rpow hr.ne').comp (by fun_prop)
 have J:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 norm_num at J
 apply J.congr'
 filter_upwards [wall_interval_eventually] with t ht
 unfold spinGap longPacket longWallDim positiveWall
 simp [ht.1]
 congr 1
 ring
theorem wall_weighted_residue_limit(a:ℝ){l:ℕ}(hl:0<l){r:ℝ}(hr:0<r):
 Tendsto (fun g:ℝ=>(2*g*scalarCoeff (longPacket a l g) 0)*r^(spinGap (longPacket a l g) 0))
    rightZero (𝓝 (nullGround a l*r^(2*(l:ℝ)+2-a))):=
 (wallGround_limit a hl).mul (wall_ground_radius_limit a l hr)

theorem actual_OPE_shortening_suppressed(a:ℝ){l:ℕ}(hl:0<l){r:ℝ}(hr:0<r)(hr1:r<1)
    (H0:0<nullGround a l)(C2:ℝ→ℝ)(M:ℝ)
    (HP:∀ᶠg in rightZero,0≤C2 g)
    (HB:∀ᶠg in rightZero,physicalAngularFamily (longPacket a l g) r (C2 g)≤M):
 ∀ᶠg in rightZero,
 C2 g/(2*g)≤M/(2*π^4*nullGround a l*r^(2*(l:ℝ)+2-a)):=by
 let L:=nullGround a l*r^(2*(l:ℝ)+2-a)
 have Lpos:0<L:=mul_pos H0 (rpow_pos_of_pos hr _)
 have K:=wall_weighted_residue_limit a hl hr
 have Klo: L/2<L:=by linarith
 have U:∀ᶠg in rightZero,L/2<(2*g*scalarCoeff (longPacket a l g) 0)*r^(spinGap (longPacket a l g) 0):=
    K.eventually (Ioi_mem_nhds Klo)
 filter_upwards [HP,HB,U,wall_interval_eventually] with g hgPos hgBound hgLower hg
 have G:0<2*g:=mul_pos (by norm_num) hg.1
 have A:=actual_family_positive_ground (longPacket a l g) hr hr1 hgPos
 have D:0<2*π^4*nullGround a l*r^(2*(l:ℝ)+2-a):=by positivity
 apply (le_div_iff₀ D).2
 have B:0≤C2 g/(2*g):=div_nonneg hgPos G.le
 calc
   _=(C2 g/(2*g))*(4*π^4)*(L/2):=by unfold L;ring
   _≤(C2 g/(2*g))*(4*π^4)*((2*g*scalarCoeff (longPacket a l g) 0)*r^(spinGap (longPacket a l g) 0)):=
       mul_le_mul_of_nonneg_left hgLower.le (mul_nonneg B (by positivity))
   _=4*π^4*C2 g*scalarCoeff (longPacket a l g) 0*r^(spinGap (longPacket a l g) 0):=by
       field_simp [hg.1.ne'] <;>ring
   _≤_:=A.trans hgBound
#print axioms wallGround_limit
#print axioms actual_OPE_shortening_suppressed
end AdS5CFT4.SUSY.MarginalSpin
