import AdS5CFT4.Localization.OrdinaryLineRobinMode
/-! The genuine finite-cutoff circle Gaussian determinant in
the selected massless S⁵ sector. Each n>0 has two real modes;
the one constant mode per field is retained separately with
a positive IR regulator μ. Source quadratic mode assignment
is independent of the complete interacting worldsheet theory. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.OrdinaryLine.Robin

def stiffness(T κ:ℝ)(n:ℕ):ℝ:=T*π*((n:ℝ)+κ)/2
def action(b:Bool)(n:ℕ)(T κ A:ℝ):ℝ:=bulkAction b n T A+boundaryAction b n T κ A
def oneMode(b:Bool)(n:ℕ)(T κ:ℝ):ℝ:=∫A:ℝ,exp (-action b n T κ A)
def pairMode(n:ℕ)(T κ:ℝ):ℝ:=
  ∫A:ℝ,∫B:ℝ,exp (-(action false n T κ A+action true n T κ B))

theorem stiffness_pos{n:ℕ}(N:0<n){T κ:ℝ}(P:0<T)(K:0≤κ):0<stiffness T κ n:=by
  unfold stiffness;positivity
theorem action_read(b:Bool){n:ℕ}(N:0<n)(T κ A:ℝ):
    action b n T κ A=stiffness T κ n*A^2:=by
  rw [action,complete_action b N,stiffness];ring
theorem one_mode_integral(b:Bool){n:ℕ}(N:0<n)(T κ:ℝ):
    oneMode b n T κ=sqrt (π/stiffness T κ n):=by
  unfold oneMode
  simp_rw [action_read b N,←neg_mul]
  exact integral_gaussian _
theorem oneMode_L1(b:Bool){n:ℕ}(N:0<n){T κ:ℝ}(P:0<T)(K:0≤κ):
    Integrable (fun A:ℝ=>exp (-action b n T κ A)):=by
  simp_rw [action_read b N,←neg_mul]
  exact integrable_exp_neg_mul_sq (stiffness_pos N P K)
theorem pair_integral{n:ℕ}(N:0<n){T κ:ℝ}(P:0<T)(K:0≤κ):
    pairMode n T κ=π/stiffness T κ n:=by
  unfold pairMode
  simp_rw [neg_add,exp_add,integral_const_mul]
  rw [show (∫A:ℝ,exp (-action true n T κ A))=oneMode true n T κ from rfl]
  rw [integral_mul_const,show (∫A:ℝ,exp (-action false n T κ A))=oneMode false n T κ from rfl]
  rw [one_mode_integral false N,one_mode_integral true N,←sq,sq_sqrt (by positivity [stiffness_pos N P K])]

theorem pair_integrable{n:ℕ}(N:0<n){T κ:ℝ}(P:0<T)(K:0≤κ):
    Integrable (fun AB:ℝ×ℝ=>exp (-(action false n T κ AB.1+action true n T κ AB.2)))
      ((volume:Measure ℝ).prod (volume:Measure ℝ)):=by
  simp_rw [neg_add,exp_add]
  exact (oneMode_L1 false N P K).mul_prod (oneMode_L1 true N P K)

def ratio(n:ℕ)(T κ:ℝ):ℝ:=pairMode n T κ/pairMode n T 0
theorem actual_ratio{n:ℕ}(N:0<n){T κ:ℝ}(P:0<T)(K:0≤κ):
    ratio n T κ=(n:ℝ)/((n:ℝ)+κ):=by
  have H:(0:ℝ)<n:=by exact_mod_cast N
  rw [ratio,pair_integral N P K,pair_integral N P le_rfl]
  unfold stiffness
  field_simp [P.ne',H.ne',pi_ne_zero,show (n:ℝ)+κ≠0 by positivity]
  <;>ring

def finiteRatio(M:ℕ)(T κ:ℝ):ℝ:=∏j∈range M,ratio (j+1) T κ ^(5:ℕ)
def finiteFree(M:ℕ)(T κ:ℝ):ℝ:=-log (finiteRatio M T κ)

theorem true_finite_free(M:ℕ){T κ:ℝ}(P:0<T)(K:0≤κ):
    finiteFree M T κ=5*∑j∈range M,log (1+κ/((j:ℝ)+1)):=by
  unfold finiteFree finiteRatio
  have E(j:ℕ):ratio (j+1) T κ=((j+1:ℕ):ℝ)/(((j+1:ℕ):ℝ)+κ):=actual_ratio (by omega) P K
  simp_rw [E]
  rw [log_prod (fun j _=>by positivity)]
  simp_rw [log_pow]
  have H(j:ℕ): log (((j+1:ℕ):ℝ)/(((j+1:ℕ):ℝ)+κ))=
      -log (1+κ/((j:ℝ)+1)):=by
    rw [show ((↑(j+1:ℕ):ℝ)/((↑(j+1:ℕ):ℝ)+κ))=(1+κ/((j:ℝ)+1))⁻¹ by
      push_cast;field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+1+κ≠0 by positivity] <;>ring,log_inv]
  simp_rw [H]
  push_cast
  simp_rw [mul_neg,Finset.sum_neg_distrib,←Finset.mul_sum,neg_neg]

def zeroMode(T μ κ:ℝ):ℝ:=∫A:ℝ,exp (-T*π*(μ+κ)*A^2)
theorem zero_integral(T μ κ:ℝ):zeroMode T μ κ=sqrt (π/(T*π*(μ+κ))):=by
  unfold zeroMode
  simp_rw [show ∀A:ℝ,-T*π*(μ+κ)*A^2=-(T*π*(μ+κ))*A^2 by intro;ring]
  exact integral_gaussian _
theorem zero_free{T μ κ:ℝ}(P:0<T)(U:0<μ)(K:0≤κ):
    -5*log (zeroMode T μ κ/zeroMode T μ 0)=5/2*log (1+κ/μ):=by
  rw [zero_integral,zero_integral,log_div (by positivity) (by positivity),
    log_sqrt (by positivity),log_sqrt (by positivity)]
  rw [show -5*(log (π/(T*π*(μ+κ)))/2-log (π/(T*π*(μ+0)))/2)=
      -(5/2)*(log (π/(T*π*(μ+κ)))-log (π/(T*π*(μ+0)))) by ring]
  rw [←log_div (by positivity : 0<π/(T*π*(μ+κ))).ne'
    (by positivity : 0<π/(T*π*(μ+0))).ne']
  rw [show (π/(T*π*(μ+κ)))/(π/(T*π*(μ+0)))=(1+κ/μ)⁻¹ by
    field_simp [P.ne',U.ne',pi_ne_zero,show μ+κ≠0 by positivity];ring,log_inv]
  ring

#print axioms pair_integrable
#print axioms true_finite_free
#print axioms zero_free
end AdS5CFT4.Localization.OrdinaryLine.Robin
