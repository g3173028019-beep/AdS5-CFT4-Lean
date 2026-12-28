import AdS5CFT4.Localization.SphereBridgeStrongPointwise
/-! # Fixed-rank strong two-source Wilson logarithmic slope
The original finite-colour Gaussian matrix pair has distinct
same/opposite orientation optimal linear sources. The two-sided
Gaussian moment bounds give the actual logarithmic growth as the
sources are scaled together, with no exchange with the rank limit.
-/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped Topology
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def jointWilson{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):ℝ:=
    ∫z:ColourState N m,wilsonPairReal g t s d i k z ∂colourMeasure N m
def optSource{m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):ℝ:=
    optV (actualCoeff g t d i) (actualCoeff g s d k)
theorem choose_diagonal{N m:ℕ}(N2:2≤N)(a b:Fin m→ℝ):
    ∃i k:Fin N,if 0≤coefCross a b then i=k else i≠k:=by
  let i:Fin N:=⟨0,by omega⟩
  let k:Fin N:=⟨1,by omega⟩
  by_cases S:0≤coefCross a b
  · exact ⟨i,i,by simp [S]⟩
  · exact ⟨i,k,by simp [S,i,k]⟩
theorem joint_lower{N m:ℕ}[NeZero N](N2:2≤N)(g t s T:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Real.exp (T^2*optSource g t s d i k/2)≤jointWilson (N:=N) g (T*t) (T*s) d i k:=by
  obtain ⟨a,b,B⟩:=choose_diagonal N2 (actualCoeff g t d i) (actualCoeff g s d k)
  set h:=dualColour (actualCoeff g t d i) (actualCoeff g s d k) (diagCoord a) (diagCoord b)
  have H:colourSq h=optSource g t s d i k:=diagonal_dual_opt _ _ _ _ B
  have J:=integral_mono (colour_linear_i h T)
    (wilson_pair_i (N:=N) g (T*t) (T*s) d i k) (fun z↦wilson_scaled_lower g t s T d i k z a b)
  rwa [colour_linear_mgf,H] at J
theorem young_saddle{V X T q:ℝ}(V0:0≤V)(X0:0≤X)(T0:0≤T)(Q:0<q):
    T*Real.sqrt V*Real.sqrt X≤T^2*V/(2*q)+q/2*X:=by
  have H:=sq_nonneg (T*Real.sqrt V-q*Real.sqrt X)
  have VA:=Real.sq_sqrt V0
  have XA:=Real.sq_sqrt X0
  have E:2*q*(T*Real.sqrt V*Real.sqrt X)≤T^2*V+q^2*X:=by
    rw [sub_sq,mul_pow,mul_pow,VA,XA] at H
    nlinarith
  calc _≤(T^2*V+q^2*X)/(2*q):=(le_div_iff₀ (by positivity)).mpr (by nlinarith)
    _=_:=by field_simp <;> ring
theorem joint_upper{N m:ℕ}[NeZero N](g t s:ℝ){T q:ℝ}(T0:0≤T)(Q:0<q)(Q1:q<1)
    (d:Fin m→ℝ)(i k:ℕ):
    jointWilson (N:=N) g (T*t) (T*s) d i k≤(N:ℝ)^2*
      Real.exp (T^2*optSource g t s d i k/(2*q))*((Real.sqrt (1-q))⁻¹)^(N^2*m):=by
  have B:q/2<1/2:=by linarith
  have L:=optV_nonneg (actualCoeff g t d i) (actualCoeff g s d k)
  let C:ℝ:=(N:ℝ)^2*Real.exp (T^2*optSource g t s d i k/(2*q))
  have H:Integrable (fun z:ColourState N m↦C*Real.exp (q/2*colourSq z)) (colourMeasure N m):=
    (colour_quadratic_i (N:=N) (m:=m) B).const_mul _
  have E(z:ColourState N m):wilsonPairReal g (T*t) (T*s) d i k z≤C*Real.exp (q/2*colourSq z):=by
    refine (wilson_scaled_upper g t s T0 d i k z).trans ?_
    unfold C
    rw [mul_assoc ((N:ℝ)^2),←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (young_saddle L (colour_sq_nonneg z) T0 Q)) (by positivity)
  have J:=integral_mono (wilson_pair_i (N:=N) g (T*t) (T*s) d i k) H E
  rwa [integral_const_mul,colour_quadratic_mgf B,show (1-2*(q/2))=1-q by ring] at J
theorem scaled_log_slope{N m:ℕ}[NeZero N](N2:2≤N)(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Tendsto (fun T:ℝ↦Real.log (jointWilson (N:=N) g (T*t) (T*s) d i k)/T^2)
      atTop (𝓝 (optSource g t s d i k/2)):=by
  let V:=optSource g t s d i k
  let gupper:ℝ→ℝ:=fun T↦V/(2*(1-1/T))+(2*Real.log (N:ℝ)+(N^2*m:ℕ)*(Real.log T/2))/T^2
  have IT:Tendsto (fun T:ℝ↦T⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have K:Tendsto (fun T:ℝ↦(1-1/T)) atTop (𝓝 1):=by
    have C:Tendsto (fun _T:ℝ↦(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
    simpa only [one_div,sub_zero] using C.sub IT
  have J:Tendsto (fun T:ℝ↦Real.log T/T^2) atTop (𝓝 0):=by
    simpa only [Real.rpow_two] using (isLittleO_log_rpow_atTop (r:=2) (by norm_num)).tendsto_div_nhds_zero
  have D:Tendsto (fun T:ℝ↦(T^2)⁻¹) atTop (𝓝 0):=by
    simpa only [←inv_pow,zero_pow (by decide:2≠0)] using IT.pow 2
  have F:Tendsto gupper atTop (𝓝 (V/2)):=by
    have H:∀T:ℝ,gupper T=V/(2*(1-1/T))+(2*Real.log (N:ℝ))*(T^2)⁻¹+
        ((N^2*m:ℕ):ℝ)/2*(Real.log T/T^2):=by intro T;unfold gupper;ring
    rw [show gupper=(fun T:ℝ↦V/(2*(1-1/T))+(2*Real.log (N:ℝ))*(T^2)⁻¹+
        ((N^2*m:ℕ):ℝ)/2*(Real.log T/T^2)) from funext H]
    have C:Tendsto (fun _T:ℝ↦V) atTop (𝓝 V):=tendsto_const_nhds
    simpa only [Pi.div_apply,mul_one,mul_zero,add_zero] using (((C.div (K.const_mul 2) (by norm_num:2*(1:ℝ)≠0)).add
      (D.const_mul (2*Real.log (N:ℝ)))).add (J.const_mul (((N^2*m:ℕ):ℝ)/2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with T HT
    have L:=joint_lower (N:=N) N2 g t s T d i k
    have A:=Real.log_le_log (Real.exp_pos _) L
    rw [Real.log_exp] at A
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with T HT
    have T0:0<T:=by linarith
    let q:ℝ:=1-1/T
    have Q0:0<q:=by unfold q;rw [sub_pos];exact (div_lt_iff₀ T0).mpr (by linarith)
    have Q1:q<1:=by unfold q;have:=one_div_pos.mpr T0;linarith
    have U:=joint_upper (N:=N) g t s T0.le Q0 Q1 d i k
    have P:0<jointWilson (N:=N) g (T*t) (T*s) d i k:=(Real.exp_pos _).trans_le (joint_lower N2 g t s T d i k)
    have A:=Real.log_le_log P U
    have E:0<1-q:=by linarith
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_exp,Real.log_pow,Real.log_inv,Real.log_sqrt E.le,show 1-q=T⁻¹ by unfold q;ring,
      Real.log_inv] at A
    unfold gupper
    apply (div_le_iff₀ (by positivity)).mpr
    unfold q at A
    -- Multiplication by T² restores the exact two logarithmic bounds.
    convert A using 1 <;> field_simp <;> ring
#print axioms joint_lower
#print axioms joint_upper
#print axioms scaled_log_slope
end AdS5CFT4.Localization.SphereBridge
