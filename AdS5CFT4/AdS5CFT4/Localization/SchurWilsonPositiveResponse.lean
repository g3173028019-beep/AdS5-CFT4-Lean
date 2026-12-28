import AdS5CFT4.Localization.AnisotropicHermiteSquare
import AdS5CFT4.Localization.AnisotropicWireResponse
import AdS5CFT4.Localization.SchurWilsonStrong
/-! Actual finite-N arbitrary Young-representation Wilson loop
and logarithmic-coupling response. The law on tableau × unshifted
Hermite occupation is derived from the genuine squared Slater formula.
Physical Bremsstrahlung identification B_R=(2π²)⁻¹∂log W_R/∂log λ
is a separate protected Ward input, not needed for this positivity. -/
noncomputable section
open Real Finset Polynomial
namespace AdS5CFT4.Localization.SchurWilsonTableaux
open AnisotropicWilson
abbrev Label{c:ℕ}(h:Fin c→ℕ)(N:ℕ):=Tableau h N × Occupation N
def mu{c N:ℕ}{h:Fin c→ℕ}(i:Label h N):cartan N:=traceFree (weight i.1)
def aRate{c N:ℕ}{h:Fin c→ℕ}(i:Label h N):ℝ:=lengthSq (mu i)/2
def degree{c N:ℕ}{h:Fin c→ℕ}(i:Label h N):ℕ:=gapDegree i.2
def probWeight{c N:ℕ}{h:Fin c→ℕ}(i:Label h N):ℝ:=factor i.2*(amp (mu i) i.2)^2/normFactor h N

theorem norm_pos{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N):0<normFactor h N:=by
  letI:Nonempty (Tableau h N):=⟨highest h H⟩
  unfold normFactor
  exact mul_pos (by exact_mod_cast Fintype.card_pos) (partition_pos N)
theorem prob_nonneg{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(i:Label h N):0≤probWeight i:=by
  unfold probWeight AnisotropicWilson.factor
  exact div_nonneg (by positivity) (norm_pos H).le
theorem rate_nonneg{c N:ℕ}{h:Fin c→ℕ}(i:Label h N):0≤aRate i:=by
  unfold aRate lengthSq
  positivity
theorem amp_exists{N:ℕ}(v:cartan N):∃a:Occupation N,0<factor a*(amp v a)^2:=by
  have P:=constant_positive v
  unfold positivePoly at P
  rw [finsetSum_coeff] at P
  by_contra! E
  apply (not_lt_of_ge (sum_nonpos (s:=univ) (fun a _↦?_))) P
  simp only [coeff_monomial,Finsupp.single_apply]
  split_ifs
  · exact E a
  · exact le_rfl
theorem some_positive{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N):∃i:Label h N,0<probWeight i:=by
  obtain ⟨a,A⟩:=amp_exists (traceFree (weight (highest h H)))
  exact ⟨(highest h H,a),div_pos A (norm_pos H)⟩
theorem strict_rate{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)
    (K:∃f:Tableau h N,0<lengthSq (traceFree (weight f))):
    ∃i:Label h N,0<probWeight i∧0<aRate i:=by
  obtain ⟨f,F⟩:=K
  obtain ⟨a,A⟩:=amp_exists (traceFree (weight f))
  exact ⟨(f,a),div_pos A (norm_pos H),div_pos F (by norm_num)⟩

def exactW{c:ℕ}(h:Fin c→ℕ)(N:ℕ)(s:ℝ):ℝ:=irrepSU h N (sqrt (exp s))

theorem actual_mixture{c:ℕ}(h:Fin c→ℕ)(N:ℕ)(s:ℝ):
    exactW h N s=AnisotropicResponse.Z (probWeight (h:=h) (N:=N)) aRate degree s:=by
  unfold exactW irrepSU
  simp_rw [source_positive_coeff,sq_sqrt (exp_pos s).le,positivePoly,eval_finsetSum]
  unfold AnisotropicResponse.Z AnisotropicResponse.term
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl;intro f _
  rw [mul_sum,sum_div]
  apply sum_congr rfl;intro a _
  unfold probWeight aRate degree mu
  rw [eval_monomial,Real.exp_add,show (exp s)^gapDegree a=exp ((gapDegree a:ℝ)*s) by rw [←exp_nat_mul]]
  ring

def logResponse{c:ℕ}(h:Fin c→ℕ)(N:ℕ):ℝ→ℝ:=deriv (fun s↦log (exactW h N s))

theorem logResponse_actual{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N):
    logResponse h N=AnisotropicResponse.B (probWeight (h:=h) (N:=N)) aRate degree:=by
  funext s
  unfold logResponse
  simp_rw [actual_mixture]
  exact (AnisotropicResponse.d_log (a:=aRate) (prob_nonneg H) (some_positive H) degree s).deriv
theorem actual_monotone{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(s:ℝ):0≤deriv (logResponse h N) s:=by
  rw [logResponse_actual H]
  exact AnisotropicResponse.monotone_derivative (prob_nonneg H) (some_positive H) rate_nonneg degree s
theorem actual_strict{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)
    (K:∃f:Tableau h N,0<lengthSq (traceFree (weight f)))(s:ℝ):
    0<deriv (logResponse h N) s:=by
  rw [logResponse_actual H]
  exact AnisotropicResponse.strict_derivative (prob_nonneg H) rate_nonneg (strict_rate H K) degree s
theorem actual_variance{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(s:ℝ):
    deriv (logResponse h N) s=
      AnisotropicResponse.W (probWeight (h:=h) (N:=N)) aRate degree s (fun i↦aRate i*exp s)+
      AnisotropicResponse.variance (probWeight (h:=h) (N:=N)) aRate degree s:=by
  rw [logResponse_actual H]
  exact (AnisotropicResponse.response_derivative (a:=aRate) (prob_nonneg H) (some_positive H) degree s).deriv
#print axioms actual_mixture
#print axioms actual_strict
#print axioms actual_variance
end AdS5CFT4.Localization.SchurWilsonTableaux
