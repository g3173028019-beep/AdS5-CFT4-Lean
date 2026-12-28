import AdS5CFT4.Localization.OrientifoldHermiteParity
import AdS5CFT4.Localization.SelectedHermiteIntegral
/-! # Exact measured SO/Sp half-BPS fundamental Wilson loops
Use the standard root Gaussian localization convention of
Fiol–Garolera–Torrents arXiv:1406.5129 Eqs.2.11–2.16, with
matrix variance g=t² in unit Gaussian coordinates. SU/U and
SO/Sp physical coupling conventions are kept separate.
The original even (D), odd (B/C) root Jacobian weights and
vector/fundamental characters are integrated exactly. The C
root length constant is present in the unnormalized measure
and cancels only after taking the actual normalized loop.
SO(2n+1)'s neutral fundamental weight gives a real +1 term.
-/
noncomputable section
open Real Polynomial Finset Matrix MeasureTheory
open scoped BigOperators
namespace AdS5CFT4.Localization.OrientifoldWilson
open OrientifoldHermiteParity SelectedHermiteIntegral

def chosen(e N:ℕ)(i:Fin N):ℕ:=occupation e i
theorem chosen_injective(e N:ℕ):Function.Injective (chosen e N):=by
  intro i j H
  apply Fin.ext
  unfold chosen occupation at H;omega
theorem measure_weight{N:ℕ}(e:ℕ)(E:e≤1)(x:cartan N):
    weight (chosen e N) x=parityWeyl e x:=by
  exact (exact_parity_weight e E x).symm

def weightedPartition{N:ℕ}(w:cartan N→ℝ):ℝ:=∫x,w x ∂gaussianCartan N
def weightedMean{N:ℕ}(w:cartan N→ℝ)(t:ℝ):ℝ:=
  (∑j:Fin N,∫x,w x*cosh (t*x j) ∂gaussianCartan N)/(N*weightedPartition w)
theorem weight_partition{N:ℕ}(ν:Fin N→ℕ):
    weightedPartition (weight ν)=part ν:=by
  unfold weightedPartition part sourceI sourceW
  simp
theorem weight_mean{N:ℕ}(ν:Fin N→ℕ)(t:ℝ):
    weightedMean (weight ν) t=coshMean ν t:=by unfold weightedMean coshMean;rw [weight_partition]
theorem measured_parity_loop{N:ℕ}(N0:0<N)(e:ℕ)(E:e≤1)(t:ℝ):
    weightedMean (parityWeyl e :cartan N→ℝ) t=
      exp (t^2/2)*(∑j:Fin N,(laguerre (occupation e j)).eval (-(t^2)))/N:=by
  have H:weight (chosen e N)=parityWeyl e:=funext (measure_weight e E)
  rw [←H,weight_mean,measured_cosh_eq_exp _ (chosen_injective e N) N0,
    expMean_trace _ (chosen_injective e N) N0]
  simp_rw [orbital_laguerre,←mul_sum,chosen]
theorem scale_mean{N:ℕ}(w:cartan N→ℝ){c:ℝ}(C:c≠0)(N0:0<N)(P:weightedPartition w≠0)(t:ℝ):
    weightedMean (fun x↦c*w x) t=weightedMean w t:=by
  unfold weightedMean weightedPartition
  simp_rw [mul_assoc,integral_const_mul,←mul_sum]
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have Z:(∫x,w x ∂gaussianCartan N)≠0:=P
  field_simp [C,NZ,Z] <;> ring

def evenSO(N:ℕ)(t:ℝ):ℝ:=weightedMean (fun x:cartan N↦rootD x^2) t
def symplectic(N:ℕ)(t:ℝ):ℝ:=weightedMean (fun x:cartan N↦rootC x^2) t
def oddRootMean(N:ℕ)(t:ℝ):ℝ:=weightedMean (fun x:cartan N↦rootB x^2) t
def oddSO(N:ℕ)(t:ℝ):ℝ:=
  (∫x:cartan N,rootB x^2*(1+2*∑j:Fin N,cosh (t*x j)) ∂gaussianCartan N)/
    ((2*N+1)*weightedPartition (fun x:cartan N↦rootB x^2))

theorem exact_evenSO{N:ℕ}(N0:0<N)(t:ℝ):
    evenSO N t=exp (t^2/2)*(∑j:Fin N,(laguerre (2*j.val)).eval (-(t^2)))/N:=by
  unfold evenSO
  simp_rw [rootD_sq]
  simpa [occupation] using measured_parity_loop N0 0 (by norm_num) t
theorem exact_oddRoot{N:ℕ}(N0:0<N)(t:ℝ):
    oddRootMean N t=exp (t^2/2)*(∑j:Fin N,(laguerre (2*j.val+1)).eval (-(t^2)))/N:=by
  unfold oddRootMean
  simp_rw [rootB_sq]
  simpa [occupation] using measured_parity_loop N0 1 (by norm_num) t
theorem exact_symplectic{N:ℕ}(N0:0<N)(t:ℝ):
    symplectic N t=oddRootMean N t:=by
  unfold symplectic
  simp_rw [rootC_sq]
  have H:weight (chosen 1 N)=parityWeyl 1:=funext (measure_weight 1 (by norm_num))
  have P:0<weightedPartition (parityWeyl 1 :cartan N→ℝ):=by
    rw [←H,weight_partition]
    exact part_positive _ (chosen_injective 1 N)
  rw [scale_mean _ (by positivity) N0 P.ne']
  unfold oddRootMean
  simp_rw [rootB_sq]

theorem oddSO_neutral_weight{N:ℕ}(N0:0<N)(t:ℝ):
    oddSO N t=(1+2*N*oddRootMean N t)/(2*N+1):=by
  let w:cartan N→ℝ:=weight (chosen 1 N)
  have H:∀x:cartan N,rootB x^2=w x:=by intro x;rw [rootB_sq];exact (measure_weight 1 (by norm_num) x).symm
  have B:(∫x,w x ∂gaussianCartan N)=part (chosen 1 N):=weight_partition _
  have I:Integrable w (gaussianCartan N):=by
    have Q:=source_integrable (chosen 1 N) 0
    unfold sourceW at Q
    simpa [w] using Q
  have J(j:Fin N):Integrable (fun x↦w x*cosh (t*x j)) (gaussianCartan N):=by
    have L:=source_integrable (chosen 1 N) (singleSource j t)
    have M:=source_integrable (chosen 1 N) (singleSource j (-t))
    rw [show sourceW (chosen 1 N) (singleSource j t)=(fun x↦w x*Real.exp (t*x j)) by funext x;exact actual_source_exp _ j t x] at L
    rw [show sourceW (chosen 1 N) (singleSource j (-t))=(fun x↦w x*Real.exp ((-t)*x j)) by funext x;exact actual_source_exp _ j (-t) x] at M
    have K:= (L.add M).div_const 2
    apply K.congr
    filter_upwards [] with x
    unfold w
    rw [Real.cosh_eq,←neg_mul]
    simp only [Pi.add_apply]
    ring
  unfold oddSO oddRootMean weightedMean
  simp_rw [H]
  have F:∀x:cartan N,w x*(1+2*∑j:Fin N,cosh (t*x j))=
    w x+2*∑j:Fin N,w x*cosh (t*x j):=by
    intro x
    simp [←mul_sum]
    ring
  simp_rw [F]
  rw [integral_add I ((integrable_finsetSum _ (fun j _↦J j)).const_mul 2),integral_const_mul,
    integral_finsetSum _ (fun j _↦J j)]
  unfold weightedPartition
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have Z:(∫x,w x ∂gaussianCartan N)≠0:=B.trans_ne (part_positive _ (chosen_injective 1 N)).ne'
  field_simp [NZ,Z]
  <;>ring

theorem exact_oddSO{N:ℕ}(N0:0<N)(t:ℝ):
    oddSO N t=(1+2*exp (t^2/2)*(∑j:Fin N,(laguerre (2*j.val+1)).eval (-(t^2))))/(2*N+1):=by
  rw [oddSO_neutral_weight N0,exact_oddRoot N0]
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [NZ]
  <;>ring
#print axioms measured_parity_loop
#print axioms exact_evenSO
#print axioms exact_symplectic
#print axioms exact_oddSO
end AdS5CFT4.Localization.OrientifoldWilson
