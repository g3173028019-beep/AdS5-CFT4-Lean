import AdS5CFT4.Perturbative.StringTransportODE
/-! # From a noncommuting lattice row to its ordered continuum propagation

The step consistency comes from uniform continuity of the actual continuum
velocity on the compact interval. A discrete product bound propagates it
over all L lattice sites, so evaluation at the end of the loop is justified.
No commutativity, scalar exponentiation or identification of matrix eigenvalues
is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave.Euler
open Set Filter StringLax.Ordered
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def grid (n i:ℕ):ℝ:=(i:ℝ)/(n:ℝ)
def h (n:ℕ):ℝ:=(n:ℝ)⁻¹
def march (B:ℝ→Op E) (v:E) (n:ℕ):ℕ→E
  | 0=>v
  | i+1=>march B v n i+h n • B (grid n i) (march B v n i)
theorem grid_step (n i:ℕ):grid n (i+1)=grid n i+h n:=by simp [grid,h,div_eq_mul_inv,add_mul]
theorem grid_mem {n i:ℕ} (hn:n≠0) (I:i≤n):grid n i∈Icc 0 1:=by
  unfold grid;constructor
  · positivity
  · apply (div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr;simpa using (show (i:ℝ)≤n by exact_mod_cast I)
theorem increment {U D:ℝ→E} (V:∀x∈Icc (0:ℝ) 1,HasDerivWithinAt U (D x) (Icc 0 1) x)
    {x y ε:ℝ} (X:0≤x) (Y:y≤1) (XY:x≤y) (W:∀s∈Icc x y,‖D s-D x‖≤ε):
    ‖U y-U x-(y-x) • D x‖≤ε*(y-x):=by
  let g:=fun s:ℝ=>U s-(s-x) • D x
  have E (s:ℝ) (H:s∈Icc x y):HasDerivWithinAt g (D s-D x) (Icc x y) s:=by
    have C:=((hasDerivAt_id' s).sub_const x).smul_const (D x)
    simpa [g,Pi.sub_def] using ((V s ⟨X.trans H.1,H.2.trans Y⟩).mono (Icc_subset_Icc X Y)).sub C.hasDerivWithinAt
  have J:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le E W (convex_Icc _ _) (left_mem_Icc.mpr XY) (right_mem_Icc.mpr XY)
  simpa [g,sub_right_comm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr XY)] using J
theorem global_error {B:ℝ→Op E} {U:ℝ→E} {v:E} (Z:U 0=v) {K ε:ℝ} (K0:0≤K) (E0:0≤ε)
    {n:ℕ} (N:n≠0) (M:∀x∈Icc (0:ℝ) 1,‖B x‖≤K)
    (H:∀i<n,‖U (grid n (i+1))-U (grid n i)-h n • B (grid n i) (U (grid n i))‖≤ε*h n):
    ‖march B v n n-U 1‖≤ε*Real.exp K:=by
  let e:=fun i=>‖march B v n i-U (grid n i)‖;let c:=1+h n*K
  have h0:0≤h n:=by unfold h;positivity
  have c1:1≤c:=by dsimp [c];linarith [mul_nonneg h0 K0]
  have step (i:ℕ) (I:i<n):e (i+1)≤c*e i+ε*h n:=by
    let w:=march B v n i-U (grid n i)
    let d:=U (grid n (i+1))-U (grid n i)-h n • B (grid n i) (U (grid n i))
    have A:march B v n (i+1)-U (grid n (i+1))=(w+h n • B (grid n i) w)-d:=by
      simp only [march,w,d,map_sub,smul_sub];abel
    have F:‖B (grid n i) w‖≤K*‖w‖:=((B (grid n i)).le_opNorm w).trans (mul_le_mul_of_nonneg_right (M _ (grid_mem N I.le)) (norm_nonneg _))
    calc e (i+1)=‖(w+h n • B (grid n i) w)-d‖:=by change ‖march B v n (i+1)-U (grid n (i+1))‖=_;rw [A]
         _≤‖w‖+‖h n • B (grid n i) w‖+‖d‖:=(norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
         _≤_:=by rw [norm_smul,Real.norm_of_nonneg h0];dsimp [c];change _≤(1+h n*K)*‖w‖+ε*h n;nlinarith [H i I,mul_le_mul_of_nonneg_left F h0]
  have bound (i:ℕ) (I:i≤n):e i≤(i:ℝ)*(ε*h n)*c^i:=by
    induction i with
    | zero=>simp [e,march,grid,Z]
    | succ i IH=>
      apply (step i (by omega)).trans;have R:=mul_le_mul_of_nonneg_left (IH (by omega)) (show 0≤c by linarith)
      have R2:=mul_le_mul_of_nonneg_left (one_le_pow₀ c1 (n:=i+1)) (mul_nonneg E0 h0)
      rw [pow_succ] at R2 ⊢;push_cast;nlinarith
  have nc:(n:ℝ)≠0:=by exact_mod_cast N
  have F:(n:ℝ)*(ε*h n)=ε:=by unfold h;field_simp
  have C:c^n≤Real.exp K:=by simpa [c,h,div_eq_mul_inv,mul_comm K] using Real.one_add_div_pow_le_exp (m:=n) (x:=K) (by linarith [show 0≤(n:ℝ) by positivity])
  simpa [e,grid,nc,F] using (bound n le_rfl).trans (by rw [F];exact mul_le_mul_of_nonneg_left C E0)
theorem endpoint {B:ℝ→Op E} (C:Continuous B) (v:E):
    Tendsto (fun n=>march B v n n) atTop (𝓝 (T B v 1)):=by
  obtain ⟨M,MB⟩:=isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.bddAbove_image C.norm.continuousOn
  let K:=max 0 M;have K0:0≤K:=le_max_left _ _
  have bound (x:ℝ) (X:x∈Icc 0 1):‖B x‖≤K:=(MB ⟨x,X,rfl⟩).trans (le_max_right _ _)
  let U:=T B v;let D:=fun x=>B x (U x)
  have CV:ContinuousOn D (Icc 0 1):=C.continuousOn.clm_apply (continuous_T C K0 bound v)
  have DV:∀x∈Icc 0 1,HasDerivWithinAt U (D x) (Icc 0 1) x:=fun _ X=>on_interval C zero_le_one v X
  apply Metric.tendsto_nhds.mpr;intro ε e0;let η:=ε/(2*Real.exp K)
  have H0:0<η:=by dsimp [η];positivity
  obtain ⟨δ,d0,osc⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous CV) η H0
  have ht:Tendsto h atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const d0] with n n0 hsmall
  have nN:n≠0:=n0.ne';have h0:0≤h n:=by unfold h;positivity
  have W (i:ℕ) (I:i<n):
      ‖U (grid n (i+1))-U (grid n i)-h n • D (grid n i)‖≤η*h n:=by
    let x:=grid n i;let y:=grid n (i+1)
    have X:x∈Icc 0 1:=grid_mem nN I.le;have Y:y∈Icc 0 1:=grid_mem nN I
    have H:y=x+h n:=grid_step n i
    have XY:x≤y:=by linarith
    have F:=increment DV X.1 Y.2 XY (ε:=η) (fun s r=>by
      apply le_of_lt;rw [←dist_eq_norm]
      apply osc s ⟨X.1.trans r.1,r.2.trans Y.2⟩ x X
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr r.1)];linarith [r.2])
    change ‖U y-U x-h n • D x‖≤η*h n
    simpa only [show y-x=h n by rw [H];ring] using F
  rw [dist_eq_norm]
  have J:=global_error (B:=B) (U:=U) (at_zero B v) K0 H0.le nN bound W
  exact lt_of_le_of_lt J (by dsimp [η];have E:=Real.exp_pos K;field_simp;linarith)
end AdS5CFT4.Perturbative.LongWave.Euler
#print axioms AdS5CFT4.Perturbative.LongWave.Euler.endpoint
