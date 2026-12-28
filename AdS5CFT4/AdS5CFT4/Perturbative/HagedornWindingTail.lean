import AdS5CFT4.Perturbative.HagedornWindingTrace
/-! # No other simple-trace winding can contribute at the first pole

The free actual on-shell boson and fermion characters are used with
their physical winding signs. Choose a fugacity window y≤b<sqrt(yH).
All windings k≥2 then stay a uniform distance from any zero of the
free denominator, while the signed interaction trace decays at least
geometrically in k. This is an absolute bound of the entire tail.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open Real Filter Set
open scoped Topology InnerProductSpace
open AdS5CFT4.Moduli.Letters (ZB ZF bosonShell fermionShell yH yH_range hagedorn_factor true_single_particle)
variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def signedFree (y : ℝ) (k : ℕ) := ZB y+(-1:ℝ)^k*ZF y

theorem fermion_nn {t : ℝ} (ht : 0≤t) (h1 : t<1) : 0≤ZF t := by
  unfold ZF
  rw [(true_single_particle ht h1).2.tsum_eq]
  have Q : 0<1-t^2 := sub_pos.mpr (pow_lt_one₀ ht h1 (by decide))
  positivity

theorem signed_den_lower {t b : ℝ} (ht : 0≤t) (h1 : t<1) (htb : t≤b^2)
    (hb : b^2<yH) (k : ℕ) : yH-b^2≤1-signedFree t k := by
  have hs : t<yH := htb.trans_lt hb
  have F := hagedorn_factor ht h1
  have d1 : 1≤(1+t)^4 := one_le_pow₀ (by linarith)
  have d2 : 1≤2+sqrt 3-t := by linarith [sqrt_nonneg 3]
  have d12 : 1≤(1+t)^4*(2+sqrt 3-t) := by nlinarith only [mul_le_mul d1 d2 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤(1+t)^4)]
  have dn : 0<(1-t^2)^3 := pow_pos (sub_pos.mpr (pow_lt_one₀ ht h1 (by decide))) _
  have dl : (1-t^2)^3≤1 := pow_le_one₀ (sub_nonneg.mpr (pow_lt_one₀ ht h1 (by decide)).le) (by nlinarith [sq_nonneg t])
  have hphase : (-1:ℝ)^k≤1 := by
    calc _≤|(-1:ℝ)^k| := le_abs_self _
         _=_ := by simp [abs_pow]
  calc
    yH-b^2≤yH-t := sub_le_sub_left htb _
    _≤((1+t)^4*(2+sqrt 3-t))*(yH-t) := le_mul_of_one_le_left (sub_nonneg.mpr hs.le) d12
    _≤(1+t)^4*(2+sqrt 3-t)*(yH-t)/(1-t^2)^3 := by
      apply (le_div_iff₀ dn).mpr
      exact mul_le_of_le_one_right (by positivity : 0≤(1+t)^4*(2+sqrt 3-t)*(yH-t)) dl
    _=1-ZB t-ZF t := F.symm
    _≤1-signedFree t k := by
      unfold signedFree
      linarith [mul_le_mul_of_nonneg_right hphase (fermion_nn ht h1)]

def higherTerm (S : ThermalInput α V) (y : ℝ) (n : ℕ) : ℂ :=
  (n+2:ℕ)*signedTrace S y (n+1)/((1-signedFree (y^(n+2)) (n+1)):ℝ)

def higherSum (S : ThermalInput α V) (y : ℝ) := ∑' n,higherTerm S y n

def higherMajor (b : ℝ) (n : ℕ) :=
  ((n:ℝ)+2)*(b^4)^(n+1)*physicalTrace b/(yH-b^2)

theorem higher_term_bound (S : ThermalInput α V) {y b : ℝ}
    (hy : 0≤y) (hyb : y≤b) (h1 : b<1) (hb : b^2<yH) (n : ℕ) :
    ‖higherTerm S y n‖≤higherMajor b n := by
  have b0 := hy.trans hyb
  have y1 : y<1 := hyb.trans_lt h1
  have t1 : y^(n+2)<1 := pow_lt_one₀ hy y1 (by omega)
  have tb : y^(n+2)≤b^2 := (pow_le_pow_left₀ hy hyb _).trans
    (pow_le_pow_of_le_one b0 h1.le (by omega))
  have D := signed_den_lower (pow_nonneg hy _) t1 tb hb (n+1)
  have dp : 0<1-signedFree (y^(n+2)) (n+1) := (sub_pos.mpr hb).trans_le D
  have H := signed_trace_bound S hy hyb h1 (n+1)
  have P : 0≤(b^4)^(n+1)*physicalTrace b := (norm_nonneg _).trans H
  unfold higherTerm higherMajor
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  have E : ‖(n:ℂ)+2‖=(n:ℝ)+2 := by
    calc
      _=‖((n+2:ℕ):ℂ)‖ := by congr 1;push_cast;rfl
      _=((n+2:ℕ):ℝ) := Complex.norm_natCast _
      _=_ := by push_cast;rfl
  rw [E,mul_assoc ((n:ℝ)+2)]
  calc
    _≤((n:ℝ)+2)*((b^4)^(n+1)*physicalTrace b)/(1-signedFree (y^(n+2)) (n+1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) dp.le
    _≤_ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) P) (sub_pos.mpr hb) D

theorem higher_major_summable {b : ℝ} (b0 : 0≤b) (h1 : b<1) :
    Summable (higherMajor b) := by
  have h4 : b^4<1 := pow_lt_one₀ b0 h1 (by decide)
  have br : ‖b^4‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg b0 _)]
  have G := (hasSum_coe_mul_geometric_of_norm_lt_one br).add
    ((hasSum_geometric_of_norm_lt_one br).mul_left 2)
  have J := G.summable.mul_left (b^4*physicalTrace b/(yH-b^2))
  apply J.congr
  intro n
  unfold higherMajor
  rw [pow_succ]
  ring

theorem higher_sum_bound (S : ThermalInput α V) {y b : ℝ}
    (hy : 0≤y) (hyb : y≤b) (h1 : b<1) (hb : b^2<yH) :
    ‖higherSum S y‖≤∑' n,higherMajor b n := by
  have M := higher_major_summable (hy.trans hyb) h1
  have J := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (higher_term_bound S hy hyb h1 hb) M
  unfold higherSum
  exact (norm_tsum_le_tsum_norm J).trans (J.tsum_le_tsum (higher_term_bound S hy hyb h1 hb) M)

theorem window_exists : ∃ b:ℝ,yH<b ∧ b<1 ∧ b^2<yH := by
  have R := yH_range
  have E := sq_sqrt R.1.le
  have Q := sqrt_nonneg yH
  have h : yH<sqrt yH := lt_sqrt_self_iff.mpr ⟨R.1.ne',R.2⟩
  let b := (yH+sqrt yH)/2
  have hB : b<sqrt yH := by dsimp [b];linarith
  have b0 : 0≤b := by unfold b;linarith [R.1,Q]
  refine ⟨b,by dsimp [b];linarith,by exact hB.trans ((Real.sqrt_lt R.1.le (by norm_num)).mpr (by simpa using R.2)),?_⟩
  rw [←E]
  exact pow_lt_pow_left₀ hB b0 (by decide)

theorem higher_no_extra_pole (S : ThermalInput α V) :
    Tendsto (fun y:ℝ=>((yH-y):ℂ)*higherSum S y) (𝓝 yH) (𝓝 0) := by
  obtain ⟨b,hb,h1,hB⟩:=window_exists
  have N : ∀ᶠ y:ℝ in 𝓝 yH,y∈Ioo 0 b := isOpen_Ioo.mem_nhds ⟨yH_range.1,hb⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have C : Continuous (fun y:ℝ=>‖yH-y‖) := (continuous_const.sub continuous_id).norm
  have U := C.continuousAt (x:=yH)
  change Tendsto (fun y:ℝ=>‖yH-y‖) (𝓝 yH) (𝓝 ‖yH-yH‖) at U
  have H0 : Tendsto (fun y:ℝ=>‖yH-y‖) (𝓝 yH) (𝓝 0) := by simpa only [sub_self,norm_zero] using U
  have H := H0.mul_const (∑' n,higherMajor b n)
  rw [zero_mul] at H
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ H
  filter_upwards [N] with y hy
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (higher_sum_bound S hy.1.le hy.2.le h1 hB) (norm_nonneg _)

#print axioms signed_den_lower
#print axioms higher_sum_bound
#print axioms higher_no_extra_pole
end AdS5CFT4.Perturbative.Hagedorn
