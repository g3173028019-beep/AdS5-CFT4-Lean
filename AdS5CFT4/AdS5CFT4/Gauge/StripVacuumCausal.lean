import AdS5CFT4.Gauge.StripVacuumWidthBound
/-! True causal geometry of the same AdS5 strip. Conformal FG
metric contraction in physical T,X,Z coordinates gives the
ordinary Minkowski causal cone at every positive depth. For any
controlled differentiable causal path, integrating the actual
coordinate derivatives bounds the endpoint Euclidean separation
by elapsed T. The strip diamond yields the t=0 causal semicircle;
explicit straight rays from the diamond tips attain all its points.
No causal propagation in a different AdS dimension is imported. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set MeasureTheory Filter
open scoped Interval Topology
open AdS5CFT4.Gauge.NullWave (I metric eta delta)
def physicalTangent (dt dx dz dy₁ dy₂:ℝ):I→ℝ:=
  ![dz,(dt+dx)/sqrt 2,(dt-dx)/sqrt 2,dy₁,dy₂]
def lorentzNorm (L z dt dx dz dy₁ dy₂:ℝ):ℝ:=
  ∑i:I,∑j:I,metric L 0 z i j*physicalTangent dt dx dz dy₁ dy₂ i*
    physicalTangent dt dx dz dy₁ dy₂ j
theorem true_cone_norm (L z dt dx dz dy₁ dy₂:ℝ)(zp:0<z):
    lorentzNorm L z dt dx dz dy₁ dy₂=L^2/z^2*(-dt^2+dx^2+dz^2+dy₁^2+dy₂^2):=by
  have p:sqrt (2:ℝ)≠0:=by positivity
  have S:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  unfold lorentzNorm
  norm_num [Fin.sum_univ_succ,metric,eta,delta,physicalTangent]
  field_simp [p,zp.ne']
  ring_nf
  rw [S]
  ring
theorem cone_projection {L z dt dx dz dy₁ dy₂:ℝ}(lp:0<L)(zp:0<z)(future:0≤dt)
    (C:lorentzNorm L z dt dx dz dy₁ dy₂≤0):sqrt (dx^2+dz^2)≤dt:=by
  rw [true_cone_norm _ _ _ _ _ _ _ zp] at C
  have W:0<L^2/z^2:=by positivity
  have E: -dt^2+dx^2+dz^2+dy₁^2+dy₂^2≤0:=nonpos_of_mul_nonpos_right C W
  exact (sqrt_le_iff).mpr ⟨future,by nlinarith [sq_nonneg dy₁,sq_nonneg dy₂]⟩
theorem plane_pair_bound (x z dx dz:ℝ):
    x*dx+z*dz≤sqrt (x^2+z^2)*sqrt (dx^2+dz^2):=by
  have P:0≤sqrt (x^2+z^2)*sqrt (dx^2+dz^2):=by positivity
  have B:|x*dx+z*dz|≤sqrt (x^2+z^2)*sqrt (dx^2+dz^2):=by
    apply (sq_le_sq₀ (abs_nonneg _) P).mp
    rw [sq_abs,mul_pow,sq_sqrt (by positivity :0≤x^2+z^2),sq_sqrt (by positivity :0≤dx^2+dz^2)]
    nlinarith [sq_nonneg (x*dz-z*dx)]
  exact (le_abs_self _).trans B
structure CausalPath(a b:ℝ) where
  T : ℝ→ℝ
  X : ℝ→ℝ
  Z : ℝ→ℝ
  DT : ℝ→ℝ
  DX : ℝ→ℝ
  DZ : ℝ→ℝ
  order : a≤b
  T_cont : ContinuousOn T (Icc a b)
  X_cont : ContinuousOn X (Icc a b)
  Z_cont : ContinuousOn Z (Icc a b)
  T_jet : ∀s∈Ioo a b,HasDerivAt T (DT s) s
  X_jet : ∀s∈Ioo a b,HasDerivAt X (DX s) s
  Z_jet : ∀s∈Ioo a b,HasDerivAt Z (DZ s) s
  T_int : IntervalIntegrable DT volume a b
  X_int : IntervalIntegrable DX volume a b
  Z_int : IntervalIntegrable DZ volume a b
  speed_bound : ∀s∈Ioo a b,sqrt ((DX s)^2+(DZ s)^2)≤DT s
namespace CausalPath
theorem time_order {a b:ℝ}(P:CausalPath a b):0≤P.T b-P.T a:=by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.order P.T_cont P.T_jet P.T_int]
  rw [intervalIntegral.integral_of_le P.order,integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
  exact (sqrt_nonneg _).trans (P.speed_bound s hs)
theorem endpoint_bound {a b:ℝ}(P:CausalPath a b):
    sqrt ((P.X b-P.X a)^2+(P.Z b-P.Z a)^2)≤P.T b-P.T a:=by
  let x:=P.X b-P.X a
  let z:=P.Z b-P.Z a
  let R:=sqrt (x^2+z^2)
  have Rp:0≤R:=sqrt_nonneg _
  have E:=intervalIntegral.integral_mono_on_of_le_Ioo P.order
    ((P.X_int.const_mul x).add (P.Z_int.const_mul z)) (P.T_int.const_mul R)
    (fun s hs=>(plane_pair_bound x z (P.DX s) (P.DZ s)).trans (mul_le_mul_of_nonneg_left (P.speed_bound s hs) Rp))
  rw [intervalIntegral.integral_add (P.X_int.const_mul x) (P.Z_int.const_mul z),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at E
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.order P.X_cont P.X_jet P.X_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.order P.Z_cont P.Z_jet P.Z_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.order P.T_cont P.T_jet P.T_int] at E
  change R≤P.T b-P.T a
  by_cases h:R=0
  · rw [h]; exact P.time_order
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne Rp (Ne.symm h))
    have A:R^2=x^2+z^2:=sq_sqrt (by positivity)
    change x*x+z*z≤R*(P.T b-P.T a) at E
    nlinarith
end CausalPath
theorem triangle_from_axis(u x z:ℝ):
    sqrt ((u+x)^2+z^2)≤|u|+sqrt (x^2+z^2):=by
  let R:=sqrt (x^2+z^2)
  have Rp:0≤R:=sqrt_nonneg _
  have X:|x|≤R:=(le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs];nlinarith)
  have B:u*x≤|u| * R:=(le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left X (abs_nonneg u))
  have A:R^2=x^2+z^2:=sq_sqrt (by positivity)
  apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (abs_nonneg u) Rp)).mp
  rw [sq_sqrt (by positivity)]
  change _≤(|u|+R)^2
  nlinarith [sq_abs u]
theorem causal_strip_bound {a b R:ℝ}(P:CausalPath a b)(Z0:P.Z a=0)(T0:P.T b=0)
    (diamond:|P.T a|+|P.X a|≤R):sqrt ((P.X b)^2+(P.Z b)^2)≤R:=by
  have E:=P.endpoint_bound
  rw [Z0,T0,sub_zero,zero_sub] at E
  have B:=triangle_from_axis (P.X a) (P.X b-P.X a) (P.Z b)
  have A:P.X a+(P.X b-P.X a)=P.X b:=by ring
  rw [A] at B
  exact B.trans (by linarith [neg_le_abs (P.T a)])
/-- Straight future light-cone/timelike ray from the lower tip
on the strip boundary diamond. Positive z along interior, no
boundary metric evaluation at its conformal singularity. -/
def straightT (R t:ℝ):ℝ:=-R+R*t
def straightX (x t:ℝ):ℝ:=x*t
def straightZ (z t:ℝ):ℝ:=z*t
theorem straight_ray {L R x z:ℝ}(lp:0<L)(zp:0<z)(Rp:0≤R)
    (h:sqrt (x^2+z^2)≤R)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):
    lorentzNorm L (straightZ z t) (deriv (straightT R) t) (deriv (straightX x) t)
      (deriv (straightZ z) t) 0 0≤0:=by
  have A:deriv (straightT R) t=R:=by unfold straightT; simp
  have B:deriv (straightX x) t=x:=by unfold straightX; simp
  have C:deriv (straightZ z) t=z:=by unfold straightZ; simp
  have Zp:0<straightZ z t:=mul_pos zp ht.1
  rw [A,B,C,true_cone_norm _ _ _ _ _ _ _ Zp]
  have E:x^2+z^2≤R^2:=(sqrt_le_iff).mp h |>.2
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith
#print axioms true_cone_norm
#print axioms CausalPath.endpoint_bound
#print axioms causal_strip_bound
#print axioms straight_ray
end AdS5CFT4.Gauge.StripVacuum
