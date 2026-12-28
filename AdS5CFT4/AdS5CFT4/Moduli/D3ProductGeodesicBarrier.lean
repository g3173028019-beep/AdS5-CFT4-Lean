import AdS5CFT4.Moduli.D3ProductGeodesicSphere

/-! Internal angular momentum of the genuine ten-dimensional null
worldline. Its full S5 rotation bivector follows from the constrained
geodesic equation. A nonzero internal speed is a positive effective
mass for the exterior Poincaré-AdS null projection, enforcing a
strictly positive radial turning bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter Finset
open scoped BigOperators Topology

def sphereRotation(L:ℝ)(ω u:D3Transverse)(i j:Fin 6):ℝ:=
    L^2*(ω i*u j-ω j*u i)
def sphereJ(L:ℝ)(u:D3Transverse):ℝ:=L^2*‖u‖

theorem actual_rotation_jet {S:Set ℝ}(O:IsOpen S){L:ℝ}(Lp:0<L)
    (γ:ℝ→FiveSphere)(u a:ℝ→D3Transverse)
    (jγ:∀t∈S,HasDerivAt (fun s=>(γ s).val) (u t) t)
    (ju:∀t∈S,HasDerivAt u (a t) t)
    (EL:∀t∈S,angularEL L (γ t) (a t))(i j:Fin 6){t:ℝ}(ht:t∈S):
    HasDerivAt (fun s=>sphereRotation L (γ s).val (u s) i j) 0 t:=by
  have gi(k:Fin 6):HasDerivAt (fun s=>(γ s).val k) (u t k) t:=by
    let P:D3Transverse→L[ℝ]ℝ:=EuclideanSpace.proj k
    exact P.hasFDerivAt.comp_hasDerivAt t (jγ t ht)
  have vi(k:Fin 6):HasDerivAt (fun s=>u s k) (a t k) t:=by
    let P:D3Transverse→L[ℝ]ℝ:=EuclideanSpace.proj k
    exact P.hasFDerivAt.comp_hasDerivAt t (ju t ht)
  have H:=(((gi i).fun_mul (vi j)).fun_sub ((gi j).fun_mul (vi i))).const_mul (L^2)
  apply H.congr_deriv
  rw [true_sphere_acceleration O Lp γ u a jγ ju EL ht]
  simp only [PiLp.smul_apply,smul_eq_mul]
  ring

theorem angular_rotation_conserved {S:Set ℝ}(O:IsOpen S)(C:IsPreconnected S){L:ℝ}(Lp:0<L)
    (γ:ℝ→FiveSphere)(u a:ℝ→D3Transverse)
    (jγ:∀t∈S,HasDerivAt (fun s=>(γ s).val) (u t) t)
    (ju:∀t∈S,HasDerivAt u (a t) t)
    (EL:∀t∈S,angularEL L (γ t) (a t))(i j:Fin 6){t₀:ℝ}(h₀:t₀∈S):
    EqOn (fun t=>sphereRotation L (γ t).val (u t) i j)
      (fun _=>sphereRotation L (γ t₀).val (u t₀) i j) S:=
  deriv_zero_constant O C _ (fun t ht=>actual_rotation_jet O Lp γ u a jγ ju EL i j ht) h₀

theorem actual_rotation_magnitude(L:ℝ)(ω:FiveSphere)(u:D3Transverse)(T:sphereTangent ω u):
    (∑i:Fin 6,∑j:Fin 6,(sphereRotation L ω.val u i j)^2)=2*(sphereJ L u)^2:=by
  have E(i j:Fin 6):(sphereRotation L ω.val u i j)^2=L^4*((ω.val i)^2*(u j)^2+
      (ω.val j)^2*(u i)^2-2*(ω.val i*u i)*(ω.val j*u j)):=by
    unfold sphereRotation;ring
  have E0:(∑i:Fin 6,∑j:Fin 6,(sphereRotation L ω.val u i j)^2)=
      L^4*(∑i:Fin 6,∑j:Fin 6,((ω.val i)^2*(u j)^2+(ω.val j)^2*(u i)^2-
        2*(ω.val i*u i)*(ω.val j*u j))) :=by
    simp_rw [E]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  have A:(∑i:Fin 6,∑j:Fin 6,((ω.val i)^2*(u j)^2+(ω.val j)^2*(u i)^2-
        2*(ω.val i*u i)*(ω.val j*u j))) =
        2*((∑i:Fin 6,(ω.val i)^2)*(∑i:Fin 6,(u i)^2)-(∑i:Fin 6,ω.val i*u i)^2):=by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    ring
  rw [E0,A]
  have O:∑i:Fin 6,(ω.val i)^2=1:=by
    rw [←EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp ω.property,one_pow]
  have U:∑i:Fin 6,(u i)^2=‖u‖^2:=(EuclideanSpace.real_norm_sq_eq _).symm
  have P:∑i:Fin 6,ω.val i*u i=0:=by
    have E:inner ℝ ω.val u=0:=T
    rw [PiLp.inner_apply] at E
    simpa [Real.inner_apply,mul_comm] using E
  simp [O,U,P,sphereJ] <;>ring

def energy(L z dt:ℝ):ℝ:=L^2/z^2*dt
def parallelP(L z:ℝ)(du:D3Parallel):D3Parallel:=(L^2/z^2) • du

theorem true_null_constraint {L z:ℝ}(Lp:0<L)(zp:0<z)(dt dz:ℝ)(du:D3Parallel)(u:D3Transverse)
    (null:productThroatMetric L z (fourVelocity dt du) (fourVelocity dt du) dz dz u u=0):
    z^2*((energy L z dt)^2-‖parallelP L z du‖^2)=
      (sphereJ L u)^2+L^4/z^2*dz^2:=by
  have A:L^2/z^2>0:=by positivity
  unfold energy parallelP sphereJ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos A]
  rw [productThroatMetric,minkowski_velocity,real_inner_self_eq_norm_sq] at null
  calc
    _=L^2*(L^2/z^2)*(dt^2-‖du‖^2):=by field_simp [zp.ne'] <;>ring
    _=_:=by linear_combination -L^2*null

/-- The measured exterior AdS metric norm is strictly negative when
internal momentum is nonzero, despite the full product norm being
null. The radius L is the actual common product radius. -/
theorem exterior_timelike {L z:ℝ}(Lp:0<L)(dt dz:ℝ)(du:D3Parallel)(u:D3Transverse)
    (unp:u≠0)
    (null:productThroatMetric L z (fourVelocity dt du) (fourVelocity dt du) dz dz u u=0):
    (L^2/z^2)*(minkowski4 (fourVelocity dt du) (fourVelocity dt du)+dz^2)<0:=by
  rw [productThroatMetric,real_inner_self_eq_norm_sq] at null
  have P:0<L^2*‖u‖^2:=mul_pos (sq_pos_of_pos Lp) (sq_pos_of_pos (norm_pos_iff.mpr unp))
  rw [pow_two dz]
  linarith only [null,P]

theorem z_barrier {L z:ℝ}(Lp:0<L)(zp:0<z)(dt dz:ℝ)(du:D3Parallel)(u:D3Transverse)
    (unp:u≠0)
    (null:productThroatMetric L z (fourVelocity dt du) (fourVelocity dt du) dz dz u u=0):
    let E:=energy L z dt
    let P:=parallelP L z du
    let J:=sphereJ L u
    0<E^2-‖P‖^2 ∧ J/Real.sqrt (E^2-‖P‖^2)≤z:=by
  dsimp
  have Eq:=true_null_constraint Lp zp dt dz du u null
  have JP:0<sphereJ L u:=by unfold sphereJ;exact mul_pos (sq_pos_of_pos Lp) (norm_pos_iff.mpr unp)
  let E:=energy L z dt
  let P:=parallelP L z du
  let J:=sphereJ L u
  have K:J^2≤z^2*(E^2-‖P‖^2):=by
    rw [Eq]
    exact le_add_of_nonneg_right (by positivity)
  have pp:0<E^2-‖P‖^2:=by
    by_contra h
    have A:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) (le_of_not_gt h)
    exact (not_le_of_gt (sq_pos_of_pos JP)) (K.trans A)
  refine ⟨pp,?_⟩
  apply (div_le_iff₀ (Real.sqrt_pos.2 pp)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt pp.le]
  exact K

#print axioms angular_rotation_conserved
#print axioms actual_rotation_magnitude
#print axioms true_null_constraint
#print axioms exterior_timelike
#print axioms z_barrier
end AdS5CFT4.Moduli.Causal
