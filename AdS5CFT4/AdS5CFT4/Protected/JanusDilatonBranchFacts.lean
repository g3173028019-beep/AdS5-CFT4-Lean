import AdS5CFT4.Protected.JanusDilatonSolution

/-! Exact charge-parameter threshold in the original dilaton convention,
and a genuine strictly minimal warp factor at the regular throat.
At the critical value the turning root is double, preventing the
simple-root regular chart; supercritical charge has no turning root. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open Real Set Filter
open scoped Topology
theorem every_subcritical_charge (c:ℝ)(h:c^2<81/32):
    ∃B:Branch,B.c=c:=by
  have H: c^2/24<critical:=by unfold critical;linarith
  obtain ⟨y,hy,_⟩:=unique_subcritical (show 0≤c^2/24 by positivity) H
  have Y:0<y:=by linarith [hy.1]
  have E:rootParam y=c^2/24:=by
    unfold rootParam
    apply (div_eq_iff (pow_ne_zero _ Y.ne')).2
    unfold firstIntegral at hy
    linarith [hy.2.2]
  exact ⟨⟨y,hy.1,hy.2.1,c,E.symm⟩,rfl⟩
theorem critical_charge (c:ℝ)(h:c^2=81/32){y:ℝ}(hy:0<y):
    firstIntegral (c^2/24) y=0↔y=4/3:=by
  rw [h,show (81/32:ℝ)/24=critical by norm_num [critical]]
  exact critical_iff hy
theorem supercritical_charge (c:ℝ)(h:81/32<c^2){y:ℝ}(hy:0<y):
    0<firstIntegral (c^2/24) y:=supercritical_no_turn (by unfold critical;linarith) hy
lemma firstIntegral_derivative (a y:ℝ):
    HasDerivAt (firstIntegral a) (-1+4*a*y^3) y:=by
  unfold firstIntegral
  convert (((hasDerivAt_const y (1:ℝ)).fun_sub (hasDerivAt_id' y)).fun_add
    ((hasDerivAt_pow 4 y).const_mul a)) using 1 <;>simp <;>ring
theorem double_critical_root:
    firstIntegral critical (4/3)=0∧deriv (firstIntegral critical) (4/3)=0∧
      HasDerivAt (deriv (firstIntegral critical)) (9/4) (4/3):=by
  refine ⟨(critical_iff (show 0<(4/3:ℝ) by norm_num)).mpr rfl,?_,?_⟩
  · rw [(firstIntegral_derivative critical (4/3)).deriv];norm_num [critical]
  · rw [show deriv (firstIntegral critical)=fun y=> -1+4*critical*y^3 from
      funext (fun y=>(firstIntegral_derivative critical y).deriv)]
    convert (((hasDerivAt_pow 3 (4/3:ℝ)).const_mul (4*critical)).const_add (-1)) using 1 <;>
      norm_num [critical]
theorem Branch.throat_curvature (B:Branch):
    deriv B.speedA 0*B.rate 0=4-3*B.y0∧0<4-3*B.y0:=by
  have Y:B.y 0=B.y0:=by simp [Branch.y]
  rw [B.actual_second_speed B.zero_inside,Branch.speedP,Y]
  have H:B.c^2=24*rootParam B.y0:=by linarith [B.charge]
  rw [mul_pow,H]
  unfold rootParam
  constructor
  · field_simp [B.y0_pos.ne'];ring
  · linarith [B.hi]
def criticalWarp (_:ℝ):ℝ:= -log (4/3)/2
def criticalPhi(u:ℝ):ℝ:=sqrt 8*u
lemma critical_exp (u:ℝ):exp (-2*criticalWarp u)=4/3:=by
  unfold criticalWarp
  rw [show -2*(-log ((4:ℝ)/3)/2)=log ((4:ℝ)/3) by ring,exp_log (by norm_num)]
/-- Critical branch is a genuine constant-warp AdS4×ℝ solution with
linear dilaton, not a two-asymptotic-AdS5 interface. -/
theorem actual_critical_Einstein (u z:ℝ)(hz:0<z):
    ∀a c:I,ricci criticalWarp u z a c+4*metric (criticalWarp u) z a c=
       if a=AdS5CFT4.Moduli.RGWall.Ix.r∧c=AdS5CFT4.Moduli.RGWall.Ix.r then (sqrt 8)^2/2 else 0:=by
  let D:ℝ→ℝ:=fun _=>0
  have H:∀ᶠ t in 𝓝 u,HasDerivAt criticalWarp (D t) t:=Filter.Eventually.of_forall (fun t=>hasDerivAt_const t _)
  have E:HasDerivAt D 0 u:=hasDerivAt_const _ _
  have U:HasDerivAt criticalWarp (D u) u:=hasDerivAt_const u _
  rw [true_Einstein H U E hz,critical_exp]
  norm_num [D,sq_sqrt (by norm_num:0≤(8:ℝ))]
theorem actual_critical_scalar (u z:ℝ)(hz:0<z):
    scalarLap criticalWarp criticalPhi u z=0:=by
  have U:HasDerivAt criticalWarp 0 u:=hasDerivAt_const u _
  rw [actual_scalar_lap U hz]
  have H:deriv criticalPhi=fun _=>sqrt 8:=by
    funext t
    unfold criticalPhi
    exact ((hasDerivAt_id' t).const_mul (sqrt 8)).deriv.trans (by ring)
  rw [H]
  simp
#print axioms actual_critical_Einstein
#print axioms actual_critical_scalar
#print axioms every_subcritical_charge
#print axioms double_critical_root
#print axioms Branch.throat_curvature
end AdS5CFT4.Protected.DilatonJanus
