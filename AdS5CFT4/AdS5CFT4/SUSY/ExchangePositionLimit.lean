import AdS5CFT4.SUSY.ExchangePositionRow

/-! # Lightcone asymptotics of the complete, protected-subtracted tree exchange
A single shifted Gamma leg absorbs the linear cost in the complex frequency
of the protected subtraction. The full second Mellin inverse is then subject
to ordinary dominated convergence, retaining its physical protected U term. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier

def weighted (a b c d V y:ℝ):=powc V (P y-2)*pair a b y*pair c d y
def lowQ:=weighted (1+p₀) b₀ p₀ (1-p₀)
def highQ:=weighted ((2+p₀)+1) b₀ p₀ (1-p₀)
def logQ:=weighted (2+p₀) b₀ (p₀+1) (1-p₀)
def leading (V:ℝ):= -(∫y,lowQ V y)
def logged (V:ℝ):= -(∫y,logQ V y)
def quotient (V U:ℝ):=(invM tree U V-(U:ℂ)*leading V)/((U:ℂ)^2*(log U:ℂ))
def remainder (V R y:ℝ):=dQ V y*avg (energy y) R

theorem w_int {a b c d V:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)(v:0<V):Integrable (weighted a b c d V):=by
  have s:=pair_product_int A B C D 0
  have t:Continuous (weighted a b c d V):= ((Complex.continuous_exp.comp (continuous_const.mul
    (P_cont.sub continuous_const))).mul (pair_cont A B)).mul (pair_cont C D)
  apply (s.norm.const_mul (V^(p₀-2))).mono' t.aestronglyMeasurable
  filter_upwards with y
  change ‖powc V (P y-2)*pair a b y*pair c d y‖≤V^(p₀-2)*‖phase y 0*pair a b y*pair c d y‖
  rw [norm_mul,norm_mul,norm_mul,norm_mul,phase_norm,one_mul,pc_norm _ _ v]
  rw [show (P y-2).re=p₀-2 by simp [re_p]];apply le_of_eq;ring

theorem wi {V:ℝ}(v:0<V):Integrable (dQ V) ∧ Integrable (lowQ V) ∧ Integrable (highQ V) ∧ Integrable (logQ V):=by
  refine ⟨?_,w_int (by norm_num) (by norm_num) (by norm_num) (by norm_num) v,
    w_int (by norm_num) (by norm_num) (by norm_num) (by norm_num) v,w_int (by norm_num) (by norm_num) (by norm_num) (by norm_num) v⟩
  apply (w_int (a:=2+p₀) (b:=b₀) (c:=p₀) (d:=1-p₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num) v).congr
  filter_upwards with y;unfold dQ weighted ext;ring

theorem marks (V y:ℝ):
    dQ V y/(energy y-1)=lowQ V y ∧ energy y*dQ V y=highQ V y ∧
    dQ V y*(2-energy y)= -logQ V y:=by
  have s:=Hahn.shifted (a:=1+p₀) (b:=b₀) (by norm_num) (by norm_num) y
  have t:=Hahn.shifted (a:=2+p₀) (b:=b₀) (by norm_num) (by norm_num) y
  have u:=Hahn.shifted (a:=p₀) (b:=1-p₀) (by norm_num) (by norm_num) y
  have h: (1+p₀:ℝ)+1=2+p₀:=by ring
  rw [h] at s
  have A:((1+p₀:ℝ):ℂ)+freq y=energy y-1:=by unfold energy P;push_cast;ring
  have B:((2+p₀:ℝ):ℂ)+freq y=energy y:=by unfold energy P;push_cast;ring
  have nz:energy y-1≠0:=by intro e;have h:=congrArg Complex.re e;simp [cre,Complex.sub_re] at h;norm_num at h
  unfold dQ ext lowQ highQ logQ weighted
  rw [A] at s;rw [B] at t
  refine ⟨?_,?_,?_⟩
  · rw [s.1];field_simp [nz]
  · rw [t.1];ring
  · rw [u.1];unfold energy P;ring

theorem rem_meas (V R:ℝ):AEStronglyMeasurable (remainder V R) volume:=by
  have J:Measurable (fun p:ℝ×ℝ↦density (energy p.1) R (R*p.2)):=by
    unfold density remain slopeEnd oneEnd energy P freq powc;fun_prop
  have B:Continuous (dQ V):=(Complex.continuous_exp.comp (continuous_const.mul (P_cont.sub continuous_const))).mul
      ((pair_cont (by norm_num) (by norm_num)).mul (pair_cont (by norm_num) (by norm_num)))
  exact B.aestronglyMeasurable.mul (J.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)

def dom (V y:ℝ):=(5*‖dQ V y‖+‖highQ V y‖)*(∫x,env 1 x)
theorem dom_int {V:ℝ}(v:0<V):Integrable (dom V):=
  ((((wi v).1.norm.const_mul 5).add (wi v).2.2.1.norm).mul_const _)
theorem rem_bound (V y:ℝ){R:ℝ}(H:1≤R):‖remainder V R y‖≤dom V y:=by
  unfold remainder;rw [norm_mul];apply (mul_le_mul_of_nonneg_left (bound (energy y) (by rw [cre];norm_num) H) (norm_nonneg _)).trans
  unfold dom price;rw [←(marks V y).2.1,norm_mul];apply le_of_eq;ring
theorem rem_int {V R:ℝ}(v:0<V)(H:1≤R):Integrable (remainder V R):=
  (dom_int v).mono' (rem_meas V R) (ae_of_all _ (fun y↦rem_bound V y H))

theorem dct {V:ℝ}(v:0<V):Tendsto (fun R↦∫y,remainder V R y) atTop (𝓝 (logged V)):=by
  unfold logged;rw [←integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (dom V) (Eventually.of_forall (fun R↦rem_meas V R))
    ((eventually_ge_atTop (1:ℝ)).mono (fun R h↦ae_of_all _ (fun y↦rem_bound V y h))) (dom_int v)
  filter_upwards with y
  rw [←(marks V y).2.2];exact (limit (energy y) (by rw [cre];norm_num)).const_mul _

theorem expansion {V:ℝ}(v:0<V){R:ℝ}(H:1≤R):
    invM tree (exp (-R)) V=(exp (-R):ℂ)*leading V-((exp (-2*R)*R:ℝ):ℂ)*(∫y,remainder V R y):=by
  unfold invM;rw [integral_prod _ (inverse_int tree_dom (exp_pos _) v)]
  have Q (y:ℝ): (∫x,input tree (y,x)*powc (exp (-R)) (P x)*powc V (P y-2))=
    -(exp (-R):ℂ)*lowQ V y-((exp (-2*R)*R:ℝ):ℂ)*remainder V R y:=by
    rw [row R V y H,←(marks V y).1];unfold remainder;ring
  simp_rw [Q];rw [integral_sub ((wi v).2.1.const_mul _) ((rem_int v H).const_mul _),integral_const_mul,integral_const_mul]
  unfold leading;ring

theorem original_limit {V:ℝ}(v:0<V):Tendsto (quotient V) (𝓝[>] 0) (𝓝 (logged V)):=by
  have T:Tendsto (fun U:ℝ↦ -log U) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  apply ((dct v).comp T).congr'
  filter_upwards [self_mem_nhdsWithin,T.eventually (eventually_ge_atTop (1:ℝ))] with U u r
  change 0<U at u;change 1≤ -log U at r
  let R:= -log U
  have e:exp (-R)=U:=by simp [R,exp_log u]
  have sq:exp (-2*R)=U^2:=by rw [←e,pow_two,←exp_add];congr 1;ring
  have E:=expansion v r
  change invM tree (exp (-R)) V=_ at E;rw [e,sq] at E
  change (∫y,remainder V R y)=quotient V U
  unfold quotient;rw [E,show log U= -R by simp [R]]
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (show R≠0 by change -log U≠0;linarith)
  have un:(U:ℂ)≠0:=Complex.ofReal_ne_zero.mpr u.ne'
  push_cast;field_simp [rn,un] <;>ring

#print axioms original_limit
end AdS5CFT4.SUSY.ExchangeLC
