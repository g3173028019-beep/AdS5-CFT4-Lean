import AdS5CFT4.SUSY.ThermalTripleHolomorphic
/-! Actual ordered Euclidean three-point trace on the same physical
thermal circle, with independently variable nearby positive imaginary
separations. Its literal finite cutoff limit is exactly the previously
constructed complex correlation at two pure imaginary arguments.
This binds the analytic function to actual Euclidean thermal data. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Matrix BigOperators Finset NormedSpace Complex Filter
open scoped Topology Matrix.Norms.Operator

def euclidean(x:ℝ):ℂ:=-I*(x:ℂ)
def length1(d:Data)(x:ℝ):ℝ:=d.beta/3-x
def length2(d:Data)(x y:ℝ):ℝ:=d.beta/3+x-y
def length3(d:Data)(y:ℝ):ℝ:=d.beta/3+y

lemma actual_lengths(d:AnalyticData)(x y:ℝ)(hx:|x|<margin d)(hy:|y|<margin d):
    0<length1 d.base x ∧ 0<length2 d.base x y ∧ 0<length3 d.base y ∧
      length1 d.base x+length2 d.base x y+length3 d.base y=d.base.beta:=by
  obtain ⟨X1,X2⟩:=abs_lt.mp hx
  obtain ⟨Y1,Y2⟩:=abs_lt.mp hy
  unfold length1 length2 length3 margin at *
  exact ⟨by linarith [d.hot_pos,d.base.beta_pos],by linarith [d.hot_pos,d.base.beta_pos],
    by linarith [d.hot_pos,d.base.beta_pos],by ring⟩

def euclideanLeg(d:Data)(A:Source)(s:Finset ℕ)(ell:ℝ):Cut s:=
  exp ((-ell:ℝ) • energyCut d s)*sourceCut A s

lemma actual_euclidean_leg(d:Data)(A:Source)(s:Finset ℕ)(ell:ℝ)(i j:↥s):
    euclideanLeg d A s ell i j=(Real.exp (-ell*d.energy i):ℂ)*A i j:=by
  unfold euclideanLeg
  have E:=actual_cut_exp d s ((-ell:ℝ):ℂ)
  change exp ((-ell:ℝ) • energyCut d s)=_ at E
  rw [E,Matrix.diagonal_mul,←Complex.ofReal_mul,←Complex.ofReal_exp]
  rfl

def euclideanTrace(d:Data)(s:Finset ℕ)(x y:ℝ):ℂ:=
  Matrix.trace (euclideanLeg d d.A s (length1 d x)*
    euclideanLeg d d.B s (length2 d x y)*euclideanLeg d d.C s (length3 d y))

def euclideanPhysicalTrace(d:Data)(s:Finset ℕ)(x y:ℝ):ℂ:=euclideanTrace d s x y/(cutZ d s:ℂ)

lemma phase_euclidean(ω x:ℝ):complexPhase ω (euclidean x)=(Real.exp (-ω*x):ℂ):=by
  unfold complexPhase euclidean
  rw [show -I*(ω:ℂ)*(-I*(x:ℂ))=((-ω*x:ℝ):ℂ) by
    push_cast
    calc
      _=I^2*(ω:ℂ)*(x:ℂ):=by ring
      _=_:=by rw [Complex.I_sq];ring,←Complex.ofReal_exp]

lemma actual_euclidean_term(d:Data)(s:Finset ℕ)(x y:ℝ)(i j k:↥s):
    euclideanLeg d d.A s (length1 d x) i j*
    euclideanLeg d d.B s (length2 d x y) j k*
    euclideanLeg d d.C s (length3 d y) k i=
      complexCell d (i.val,j.val,k.val) (euclidean x) (euclidean y)*(partition d:ℂ):=by
  rw [actual_euclidean_leg,actual_euclidean_leg,actual_euclidean_leg]
  unfold complexCell gap1 gap2
  rw [actual_weight_read,phase_euclidean,phase_euclidean]
  unfold cycle
  have E:(Real.exp (-(length1 d x)*d.energy i):ℂ)*
      (Real.exp (-(length2 d x y)*d.energy j):ℂ)*(Real.exp (-(length3 d y)*d.energy k):ℂ)=
      (Real.exp (-(d.beta/3)*(d.energy i+d.energy j+d.energy k)):ℂ)*
      (Real.exp (-(d.energy j-d.energy i)*x):ℂ)*(Real.exp (-(d.energy k-d.energy j)*y):ℂ):=by
    simp_rw [←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    unfold length1 length2 length3
    ring
  have Z:(partition d:ℂ)≠0:=by exact_mod_cast (partition_pos d).ne'
  calc
    _=(d.A i j*d.B j k*d.C k i)*((Real.exp (-(length1 d x)*d.energy i):ℂ)*
      (Real.exp (-(length2 d x y)*d.energy j):ℂ)*(Real.exp (-(length3 d y)*d.energy k):ℂ)):=by ring
    _=(d.A i j*d.B j k*d.C k i)*((Real.exp (-(d.beta/3)*(d.energy i+d.energy j+d.energy k)):ℂ)*
      (Real.exp (-(d.energy j-d.energy i)*x):ℂ)*(Real.exp (-(d.energy k-d.energy j)*y):ℂ)):=by rw [E]
    _=_:=by field_simp [Z]


theorem actual_euclidean_trace_read(d:Data)(s:Finset ℕ)(x y:ℝ):
    euclideanTrace d s x y=
      (∑p∈s ×ˢ (s ×ˢ s),complexCell d p (euclidean x) (euclidean y))*(partition d:ℂ):=by
  unfold euclideanTrace
  rw [trace_three]
  simp_rw [actual_euclidean_term,←Finset.sum_mul,Finset.sum_product]
  congr 1
  have S(i j:ℕ):∑k:↥s,complexCell d (i,j,k.val) (euclidean x) (euclidean y)=
      ∑k∈s,complexCell d (i,j,k) (euclidean x) (euclidean y):=
    (Finset.sum_subtype s (fun k=>Iff.rfl) (fun k=>complexCell d (i,j,k) (euclidean x) (euclidean y))).symm
  simp_rw [S]
  have J(i:ℕ):∑j:↥s,∑k∈s,complexCell d (i,j.val,k) (euclidean x) (euclidean y)=
      ∑j∈s,∑k∈s,complexCell d (i,j,k) (euclidean x) (euclidean y):=
    (Finset.sum_subtype s (fun j=>Iff.rfl) (fun j=>∑k∈s,complexCell d (i,j,k) (euclidean x) (euclidean y))).symm
  simp_rw [J]
  exact (Finset.sum_subtype s (fun i=>Iff.rfl)
    (fun i=>∑j∈s,∑k∈s,complexCell d (i,j,k) (euclidean x) (euclidean y))).symm

lemma euclidean_im(x:ℝ):(euclidean x).im= -x:=by simp [euclidean,Complex.mul_im]

lemma euclidean_strip(η x:ℝ)(h:|x|<η):euclidean x∈tubeStrip η:=by
  change -η<(euclidean x).im ∧ (euclidean x).im<η
  rw [euclidean_im]
  obtain ⟨A,B⟩:=abs_lt.mp h
  exact ⟨by linarith,by linarith⟩

theorem actual_euclidean_cutoff_limit(d:AnalyticData)(x y:ℝ)
    (hx:|x|<margin d)(hy:|y|<margin d):
    Tendsto (fun s:Finset ℕ=>euclideanPhysicalTrace d.base s x y) atTop
      (𝓝 (complexCorrelation d.base (euclidean x) (euclidean y))):=by
  have H:=actual_complex_abs d (euclidean x) (euclidean y)
    (euclidean_strip _ _ hx) (euclidean_strip _ _ hy)
  have E:Tendsto (fun s:Finset ℕ=>∑p∈s ×ˢ (s ×ˢ s),complexCell d.base p (euclidean x) (euclidean y)) atTop
      (𝓝 (complexCorrelation d.base (euclidean x) (euclidean y))):=
    H.of_norm.hasSum.comp finite_triple_cofinal
  have Y:Tendsto (fun s:Finset ℕ=>(cutZ d.base s:ℂ)) atTop (𝓝 (partition d.base:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp d.base.finiteZ.hasSum
  have Z:(partition d.base:ℂ)≠0:=by exact_mod_cast (partition_pos d.base).ne'
  have W:=(E.mul_const (partition d.base:ℂ)).div Y Z
  rw [mul_div_cancel_right₀ _ Z] at W
  apply W.congr
  intro s
  unfold euclideanPhysicalTrace
  rw [actual_euclidean_trace_read]
  rfl

#print axioms actual_lengths
#print axioms actual_euclidean_trace_read
#print axioms actual_euclidean_cutoff_limit
end AdS5CFT4.SUSY.ThermalTriple
