import AdS5CFT4.Moduli.SchwingerStaticForce
/-! Finite-mass static connected branch plus external −Eℓ. Both
the barrier disappearance and the force at the collapsed string
match the independent D3 electric determinant and circular instanton.
This section concerns the connected two-branch classical string
family; no finite-temperature or quantum rate assertion. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Filter Set
open AdS5CFT4.Localization.VacuumStripMath
open AdS5CFT4.Moduli.SchwingerDisk (critical Wmass)
open scoped Topology

def staticPotential(T L z0 E Z:ℝ):ℝ:=staticEnergy T L z0 Z-E*width z0 Z
def barrierDepth(T L E:ℝ):ℝ:=sqrt (T*L^2/E)
theorem potential_jet {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L E:ℝ):
    HasDerivAt (staticPotential T L z0 E) ((force T L Z-E)*widthSlope z0 Z) Z:=by
  apply ((energy_jet zp zz T L).sub ((width_jet zp zz).const_mul E)).congr_deriv
  ring
theorem potential_cont {z0:ℝ}(zp:0<z0)(T L E:ℝ):ContinuousOn (staticPotential T L z0 E) (Ici z0):=
  (energy_cont zp T L).sub ((width_cont zp).const_mul E)
theorem potential_zero {z0:ℝ}(zp:0<z0)(T L E:ℝ):staticPotential T L z0 E z0=0:=by
  unfold staticPotential;rw [(threshold_zero zp T L).1,(threshold_zero zp T L).2];ring
theorem no_static_barrier {T L z0 E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(hE:critical T L z0≤E):
    StrictAntiOn (staticPotential T L z0 E) (Ici z0)∧
    ∀Z∈Ici z0,staticPotential T L z0 E Z≤0:=by
  have h:StrictAntiOn (staticPotential T L z0 E) (Ici z0):=by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact potential_cont zp T L E
    · intro r hr
      rw [interior_Ici] at hr
      rw [(potential_jet zp hr T L E).deriv]
      have e:force T L r<force T L z0:=(force_anti tp lp) zp (zp.trans hr) hr
      rw [force_at_probe] at e
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (e.trans_le hE)) (widthSlope_pos zp hr)
  refine ⟨h,?_⟩
  intro Z hZ
  have e:=h.antitoneOn (show z0∈Ici z0 from by simp) hZ hZ
  rw [potential_zero zp] at e
  exact e
theorem barrier_depth {T L z0 E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(ep:0<E)(sub:E<critical T L z0):
    z0<barrierDepth T L E∧force T L (barrierDepth T L E)=E:=by
  have p:0<T*L^2/E:=by positivity
  have k:0<barrierDepth T L E:=sqrt_pos.mpr p
  have sq:barrierDepth T L E^2=T*L^2/E:=sq_sqrt p.le
  have e:z0^2<T*L^2/E:=by
    unfold critical at sub
    apply (lt_div_iff₀ ep).mpr
    have v: E*z0^2<T*L^2:=(lt_div_iff₀ (sq_pos_of_pos zp)).mp sub
    simpa [mul_comm] using v
  constructor
  · apply (sq_lt_sq₀ zp.le k.le).mp
    rw [sq];exact e
  · unfold force;rw [sq]
    field_simp [tp.ne',lp.ne',ep.ne']
theorem true_static_barrier {T L z0 E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(ep:0<E)
    (sub:E<critical T L z0):
    let Zs:=barrierDepth T L E
    0<staticPotential T L z0 E Zs∧
    ∀Z∈Ici z0,staticPotential T L z0 E Z≤staticPotential T L z0 E Zs:=by
  dsimp only
  let Zs:=barrierDepth T L E
  have d:=barrier_depth tp lp zp ep sub
  have zlt:z0<Zs:=d.1
  have zf:force T L Zs=E:=d.2
  have inc:StrictMonoOn (staticPotential T L z0 E) (Icc z0 Zs):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (potential_cont zp T L E).mono Icc_subset_Ici_self
    · intro r hr
      rw [interior_Icc] at hr
      rw [(potential_jet zp hr.1 T L E).deriv]
      have e:force T L Zs<force T L r:=(force_anti tp lp) (zp.trans hr.1) (zp.trans zlt) hr.2
      rw [zf] at e
      exact mul_pos (sub_pos.mpr e) (widthSlope_pos zp hr.1)
  have dec:StrictAntiOn (staticPotential T L z0 E) (Ici Zs):=by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact (potential_cont zp T L E).mono (Ici_subset_Ici.mpr zlt.le)
    · intro r hr
      rw [interior_Ici] at hr
      have zr:=zlt.trans hr
      rw [(potential_jet zp zr T L E).deriv]
      have e:force T L r<force T L Zs:=(force_anti tp lp) (zp.trans zlt) (zp.trans zr) hr
      rw [zf] at e
      exact mul_neg_of_neg_of_pos (sub_neg.mpr e) (widthSlope_pos zp zr)
  have v:=inc (show z0∈Icc z0 Zs from ⟨le_rfl,zlt.le⟩) (show Zs∈Icc z0 Zs from ⟨zlt.le,le_rfl⟩) zlt
  rw [potential_zero zp] at v
  refine ⟨v,?_⟩
  intro Z hZ
  by_cases h:Z≤Zs
  · exact inc.monotoneOn ⟨hZ,h⟩ ⟨zlt.le,le_rfl⟩ h
  · exact dec.antitoneOn (show Zs∈Ici Zs from by simp) (le_of_not_ge h) (le_of_not_ge h)

theorem large_depth_mass {z0:ℝ}(zp:0<z0)(T L:ℝ):
    Tendsto (staticEnergy T L z0) atTop (𝓝 (2*Wmass T L z0)):=by
  have q:Tendsto (fun Z:ℝ=>z0/Z) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).const_mul z0
  have qw:Tendsto (fun Z:ℝ=>z0/Z) atTop (𝓝[Icc (0:ℝ) 1] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨q,?_⟩
    filter_upwards [eventually_ge_atTop z0] with Z hZ
    exact ratio_closed zp hZ
  have t: Tendsto (fun Z:ℝ=>tail (z0/Z)) atTop (𝓝 widthConstant):=by
    have h:ContinuousWithinAt tail (Icc (0:ℝ) 1) 0:=tail_cont 0 ⟨le_rfl,zero_le_one⟩
    rw [←tail_edges.1]
    exact h.tendsto.comp qw
  have a:Tendsto (fun Z:ℝ=>sqrt (1-(z0/Z)^4)/z0) atTop (𝓝 (1/z0)):=by
    simpa using ((continuous_sqrt.continuousAt.tendsto.comp ((q.pow 4).const_sub 1)).div_const z0)
  have b:Tendsto (fun Z:ℝ=>tail (z0/Z)/Z) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using t.mul (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  have e:staticEnergy T L z0=fun Z=>2*T*L^2*(sqrt (1-(z0/Z)^4)/z0-tail (z0/Z)/Z):=rfl
  rw [e]
  have l:=(a.sub b).const_mul (2*T*L^2)
  rw [sub_zero] at l
  rw [show 2*Wmass T L z0=2*T*L^2*(1/z0) by unfold Wmass;ring]
  exact l
#print axioms no_static_barrier
#print axioms true_static_barrier
#print axioms large_depth_mass
end AdS5CFT4.Moduli.SchwingerStatic
