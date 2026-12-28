import AdS5CFT4.Protected.GravitonEinstein
import AdS5CFT4.Protected.VectorExchangeBoundary
import AdS5CFT4.Protected.StressScalarDilation
/-! # The normalizable mode of the actual tensor metric and its radial derivative
One cannot read an OOT coefficient from an arbitrarily chosen metric:
the preceding unit matter source is retained and the Dirichlet term is zero.
The radial-shift terms are kept separately for the canonical stress. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
open scoped Topology
abbrev J:=Fin 4
def slot (z:ℝ) (u a:E4):=z^2+dist u a^2
def X (z:ℝ) (u a b:E4) (i:J):=(u i-a i)/slot z u a-(u i-b i)/slot z u b
def W (z:ℝ) (u a b:E4):=1/(dist a b^2*slot z u a*slot z u b)
def Y (z:ℝ) (u a b:E4):=(slot z u a)⁻¹-(slot z u b)⁻¹
def F (z:ℝ) (u a b:E4) (i j:J):= -(4/3:ℝ)*W z u a b*X z u a b i*X z u a b j
def shiftF (z:ℝ) (u a b:E4) (i:J):= -(4/3:ℝ)*W z u a b*Y z u a b*X z u a b i
def component (z:ℝ) (u a b:E4):=metric (coord 0 a) (coord 0 b) (coord z u)
lemma comp_tan (z:ℝ) (u a b:E4) (i j:J):component z u a b i.succ j.succ=z^4*F z u a b i j:=by
  unfold component metric H S D F X W slot v VectorExchange.K
  simp only [qcoord,coord0,coordS,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  simp [del,div_eq_mul_inv,mul_inv_rev];ring
lemma comp_mix (z:ℝ) (u a b:E4) (i:J):component z u a b 0 i.succ=z^5*shiftF z u a b i:=by
  unfold component metric H S D shiftF X Y W slot v VectorExchange.K
  simp only [qcoord,coord0,coordS,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  simp [del,div_eq_mul_inv,mul_inv_rev];ring
lemma comp_rad (z:ℝ) (u a b:E4):component z u a b 0 0=
    z^6*(-(4/3:ℝ)*W z u a b*(Y z u a b)^2):=by
  unfold component metric H S D W Y slot v VectorExchange.K
  simp only [qcoord,coord0,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  simp [del,div_eq_mul_inv,mul_inv_rev];ring
lemma slot_pos {u a:E4} (ua:u≠a) (z:ℝ):0 < slot z u a:=by
  have U:=sq_pos_of_pos (dist_pos.mpr ua);unfold slot;positivity
lemma smoothF {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (i j:J):ContDiff ℝ 1 (fun z=>F z u a b i j):=by
  have SA:ContDiff ℝ 1 (fun z=>slot z u a):=by unfold slot;fun_prop
  have SB:ContDiff ℝ 1 (fun z=>slot z u b):=by unfold slot;fun_prop
  have A:∀ z,slot z u a≠0:=fun z=>(slot_pos ua z).ne'
  have B:∀ z,slot z u b≠0:=fun z=>(slot_pos ub z).ne'
  have E:∀ z,dist a b^2*slot z u a*slot z u b≠0:=fun z=>mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (dist_pos.mpr ab).ne') (A z)) (B z)
  unfold F W X;fun_prop (disch:=assumption)
private lemma modeD (f:ℝ→ℝ) (R:ContDiff ℝ 1 f):
    Tendsto (fun z=>deriv (fun t=>t^4*f t) z/z^3) (𝓝[>] 0) (𝓝 (4*f 0)):=by
  have E: (fun z=>deriv (fun t=>t^4*f t) z/z^3)=ᶠ[𝓝[>] 0] fun z=>4*f z+z*deriv f z:=by
    filter_upwards [self_mem_nhdsWithin] with z hz;change 0<z at hz
    have D:=((hasDerivAt_pow 4 z).mul ((R.differentiable (by norm_num) z).hasDerivAt)).deriv
    change deriv (fun t=>t^4*f t) z=_ at D;rw [D];norm_num;field_simp [hz.ne'] <;> ring
  have C:ContinuousAt (fun z=>4*f z+z*deriv f z) 0:=(continuousAt_const.mul R.continuous.continuousAt).add (continuousAt_id.mul R.continuous_deriv_one.continuousAt)
  have L:Tendsto (fun z=>4*f z+z*deriv f z) (𝓝[>] 0) (𝓝 (4*f 0+0*deriv f 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
  simp only [zero_mul,add_zero] at L;exact L.congr' E.symm
theorem true_radial {u a b:E4} (ua:u≠a) (ub:u≠b) (ab:a≠b) (i j:J):
    Tendsto (fun z=>deriv (fun t=>component t u a b i.succ j.succ) z/z^3) (𝓝[>] 0)
      (𝓝 (4*F 0 u a b i j)):=by simp_rw [comp_tan];exact modeD _ (smoothF ua ub ab i j)
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.true_radial
#print axioms AdS5CFT4.Protected.Witten.Graviton.comp_rad
