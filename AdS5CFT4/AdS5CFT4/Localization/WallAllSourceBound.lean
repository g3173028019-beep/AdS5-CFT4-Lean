import AdS5CFT4.Localization.WallMassRayRegular
/-! Positivity at zero FI supplies the genuine majorant for every real
FI source, not merely one confluence ray. This bound comes from the
recursive positive quiver kernels and norm-one phases. -/
noncomputable section
open Real Finset MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallAllSource
open WallHyper WallQuiver WallRootLimit WallZeroIntegral WallEnvelope WallRegularity
def zeroValue {n:ℕ}(m:E n):ℝ:=WallFreeRate.value n*rootProd (fun i j:Fin n ↦(WallConfluent.b (π*(m j-m i)))⁻¹)
theorem zero_value {n:ℕ}(m:E n):Z n m 0=(zeroValue m:ℂ):=by
  rw [WallMassRay.all_mass_quiver,show (zeroValue m:ℂ)=(WallFreeRate.value n:ℂ)*rootProd (fun i j:Fin n ↦(WallConfluent.b (π*(m j-m i)):ℂ)⁻¹) by unfold zeroValue rootProd;push_cast <;> rfl]
theorem zero_pos {n:ℕ}(m:E n):0<zeroValue m:=by
  unfold zeroValue
  apply mul_pos
  · unfold WallFreeRate.value;positivity [WallFreeRate.Gpos n]
  · unfold rootProd; apply prod_pos;intro i _
    apply prod_pos;intro j _
    exact inv_pos.mpr (WallMassRay.root_b_pos _)
theorem phase_norm {n:ℕ}(e:ℝ)(m:E n):‖plane e m‖=1:=by
  simp [plane,norm_prod,norm_phase]
theorem hyper_nonneg {n:ℕ}(x:E n)(m:E (n+1)):0≤hypers x m:=by
  unfold hypers; apply prod_nonneg;intro i _
  apply prod_nonneg;intro j _;exact (hyper_positive _).le
theorem inner_norm {n:ℕ}(m:E (n+1))(p:ℝ)(f:E n→ℂ)(x:E n):
    ‖inner m p f x‖=(Δ x)^2*hypers x m*‖f x‖:=by
  unfold WallQuiver.inner
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_of_nonneg (hyper_nonneg x m),sq_abs,phase_norm,mul_one]
theorem zero_factor {n:ℕ}(m:E (n+1))(x:E n):
    inner m 0 (fun w↦Z n w 0) x= (↑((Δ x)^2*hypers x m*zeroValue x):ℂ):=by
  unfold WallQuiver.inner
  rw [neg_zero,plane_zero,mul_one];simp only [zero_value];push_cast <;> rfl
theorem zero_inner_norm {n:ℕ}(m:E (n+1))(x:E n):
    ‖inner m 0 (fun w↦Z n w 0) x‖=(Δ x)^2*hypers x m*zeroValue x:=by
  rw [inner_norm,zero_value,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_pos _)]
theorem inner_meas {n:ℕ}(m:E (n+1))(e:E n)(p:ℝ):
    Measurable (fun x:E n↦inner m p (fun w↦Z n w e) x):=by
  have K:Measurable (fun x:E n↦Z n x e):=(Zmeas n).comp (measurable_id.prodMk measurable_const)
  unfold WallQuiver.inner Δ hypers c s plane phase AdS4CFT3.Oscillatory.char AdS4CFT3.QuantumGas.pairProd AdS4CFT3.QuantumGas.boltz
  fun_prop (disch:=first | exact K | positivity)
theorem zero_cap {n:ℕ}(m:E (n+1))(B:ℝ)(M:∀j,|m j|≤B)(x:E n):
    ‖inner m 0 (fun w↦Z n w 0) x‖≤cap n B x:=by
  have L:=approach (fun _↦x) x 0 (∑i,|x i|) (fun _ i↦bound_one x i) (fun _↦tendsto_const_nhds)
  have K:Tendsto (fun k↦‖Z n x (ray n 0 k)‖) atTop (𝓝 ‖Z n x 0‖):=L.norm
  have J:Tendsto (fun k↦‖inner m 0 (fun w↦Z n w (ray n 0 k)) x‖) atTop
      (𝓝 ‖inner m 0 (fun w↦Z n w 0) x‖):=by
    simp only [inner_norm]
    exact K.const_mul _
  apply le_of_tendsto' J
  intro k
  simpa [ray] using envelope m (t k*0) 0 B (tpos k) M x
theorem norm_Z :∀{n:ℕ}(m e:E n),‖Z n m e‖≤zeroValue m:=by
  intro n;induction n with
  |zero=>intro m e;simp [Z,zeroValue,WallFreeRate.value,WallFreeRate.G,rootProd]
  |succ n ih =>
    intro m e
    let F:=fun x:E n ↦inner m (e 0) (fun w↦Z n w (tail e)) x
    let F0:=fun x:E n ↦inner m 0 (fun w↦Z n w 0) x
    have P(x:E n):‖F x‖≤‖F0 x‖:=by
      unfold F F0;rw [inner_norm,zero_inner_norm]
      exact mul_le_mul_of_nonneg_left (ih x (tail e)) (mul_nonneg (sq_nonneg _) (hyper_nonneg _ _))
    have I0:Integrable F0:=(cap_L1 n (∑j,|m j|)).mono'
      (inner_meas m 0 0).aestronglyMeasurable (ae_of_all _ (zero_cap m _ (bound_one m)))
    have I:Integrable F:=I0.mono (inner_meas m (tail e) (e 0)).aestronglyMeasurable (ae_of_all _ P)
    have EQ:‖∫x,F0 x‖=∫x,‖F0 x‖:=by
      have H(x:E n):F0 x=(‖F0 x‖:ℂ):=by unfold F0;rw [zero_inner_norm,zero_factor]
      have J:(∫x,F0 x)=(↑(∫x,‖F0 x‖):ℂ):=by
        calc
          _=(∫x,(‖F0 x‖:ℂ)):=integral_congr_ae (ae_of_all _ H)
          _=_:=integral_ofReal
      rw [J,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x↦norm_nonneg (F0 x))]
    have J:‖∫x,F x‖≤‖∫x,F0 x‖:=by
      rw [EQ];exact (norm_integral_le_integral_norm F).trans (integral_mono I.norm I0.norm P)
    have T:‖Z (n+1) m e‖=‖∫x,F x‖/(n.factorial:ℝ):=by
      simp [Z,F,norm_mul,norm_div,phase_norm,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
    have U:‖Z (n+1) m 0‖=‖∫x,F0 x‖/(n.factorial:ℝ):=by
      have T0:tail (0:E (n+1))=(0:E n):=by funext i;rfl
      simp [Z,F0,T0,phase_norm,div_eq_mul_inv,mul_comm]
    rw [T,show zeroValue m=‖Z (n+1) m 0‖ by rw [zero_value,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_pos m)],U]
    exact div_le_div_of_nonneg_right J (by positivity)
theorem all_cap {n:ℕ}(m:E (n+1))(e:E n)(p B:ℝ)(M:∀j,|m j|≤B)(x:E n):
    ‖inner m p (fun w↦Z n w e) x‖≤cap n B x:=by
  have J:=zero_cap m B M x
  rw [zero_inner_norm] at J
  rw [inner_norm]
  exact (mul_le_mul_of_nonneg_left (norm_Z x e) (mul_nonneg (sq_nonneg _) (hyper_nonneg _ _))).trans J
#print axioms norm_Z
#print axioms all_cap
end AdS5CFT4.Localization.WallAllSource
