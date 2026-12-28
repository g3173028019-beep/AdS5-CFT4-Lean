import AdS5CFT4.Localization.CurvatureNotebookBessel
/-! The genuine all-mode S_+ tail starting at n=4. The scaled
Taylor remainders are jointly continuous in g and the actual
unit-circle angle, by a uniform geometric majorant. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour (shiftBound shiftBound_nonneg shift_uniform shift_cont)
open AdS5CFT4.Localization.CuspLaurent

def radius:ℝ:=1/(8*π)
def box:Set (ℝ×ℝ):=Icc (-radius) radius ×ˢ univ

lemma radius_pos:0<radius:=by unfold radius;positivity
lemma g_small {g:ℝ}(G:g∈Icc (-radius) radius):4*π*|g|≤1/2:=by
  have H:=mul_le_mul_of_nonneg_left (abs_le.mpr G) (show 0≤4*π by positivity)
  exact H.trans (by unfold radius;field_simp [Real.pi_ne_zero];ring_nf;exact le_rfl)
lemma arg_small {g φ:ℝ}(G:g∈Icc (-radius) radius)(H:|φ|<π):|arg g φ|≤1:=by
  have P:=D_pos H
  have A:=g_small G
  have B:0≤4*π*|g|:=by positivity
  have C:((4*π)*|g|)^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ B A 2
  unfold arg
  rw [abs_of_nonneg (by positivity [P])]
  unfold D
  nlinarith only [C,sq_abs g,mul_nonneg (sq_nonneg g) (sq_nonneg φ),
    show (4*π*|g|)^2=16*π^2*g^2 by rw [mul_pow,mul_pow,sq_abs];ring]

lemma factor_bound(n:ℕ){φ:ℝ}(H:|φ|<π):|factor n φ|≤(4*π)^n:=by
  have P:=abs_lt.mp H
  have A:0≤π+φ:=by linarith only [P.1]
  have B:0≤π-φ:=by linarith only [P.2]
  have C:(π+φ)^n≤(2*π)^n:=pow_le_pow_left₀ A (by linarith only [P.2]) _
  have E:(π-φ)^n≤(2*π)^n:=pow_le_pow_left₀ B (by linarith only [P.1]) _
  unfold factor
  rw [abs_mul,abs_of_nonneg (by positivity :0≤(2:ℝ)^n/2)]
  have F:|(π+φ)^n-(-1:ℝ)^n*(π-φ)^n|≤2*(2*π)^n:=by
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg A,abs_of_nonneg B]
    linarith only [C,E]
  calc
    _≤(2:ℝ)^n/2*(2*(2*π)^n):=mul_le_mul_of_nonneg_left F (by positivity)
    _=(2:ℝ)^n*(2*π)^n:=by ring
    _=(2*(2*π))^n:=(mul_pow (2:ℝ) (2*π) n).symm
    _=(4*π)^n:=by congr 1;ring

def tailTerm(φ:ℝ)(n:ℕ)(p:ℝ×ℝ):ℂ:=
  ((p.1^n*normalized (n+4) p.1 φ:ℝ):ℂ)*char (-(n:ℤ)-4) p.2
def tail (φ:ℝ)(p:ℝ×ℝ):ℂ:=∑'n:ℕ,tailTerm φ n p

lemma tail_bound {φ:ℝ}(H:|φ|<π)(n:ℕ)(p:ℝ×ℝ)(P:p∈box):
    ‖tailTerm φ n p‖≤(4*π)^4*shiftBound*(1/2:ℝ)^n:=by
  unfold tailTerm normalized
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow]
  have B:=factor_bound (n+4) H
  have S:=shift_uniform (n+4) (arg p.1 φ) (arg_small P.1 H)
  rw [Real.norm_eq_abs] at S
  calc
    _≤|p.1|^n*((4*π)^(n+4)*shiftBound):=
      mul_le_mul_of_nonneg_left (mul_le_mul B S (abs_nonneg _) (by positivity)) (by positivity)
    _=(4*π)^4*shiftBound*(4*π*|p.1|)^n:=by rw [pow_add,mul_pow];ring
    _≤_:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (g_small P.1) _) (by positivity [shiftBound_nonneg])
lemma tail_major:Summable (fun n:ℕ=>(4*π)^4*shiftBound*(1/2:ℝ)^n):=
  (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_left _
lemma tail_cont {φ:ℝ}(H:|φ|<π):ContinuousOn (tail φ) box:=by
  unfold tail
  apply continuousOn_tsum _ tail_major (tail_bound H)
  intro n
  have A:Continuous (fun p:ℝ×ℝ=>((p.1^n*normalized (n+4) p.1 φ:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp ((continuous_fst.pow n).mul ((norm_cont (n+4) φ).comp continuous_fst))
  exact (A.mul ((char_cont _).comp continuous_snd)).continuousOn

def sourceS (g φ t:ℝ):ℂ:=∑'n:ℕ,(sourceI (n+1) g φ:ℂ)*char (-(n:ℤ)-1) t
def ratio1(g φ t:ℝ):ℂ:=char (-1) t+
  (g:ℂ)*(normalized 2 g φ/normalized 1 g φ:ℝ)*char (-2) t+
  (g:ℂ)^2*(normalized 3 g φ/normalized 1 g φ:ℝ)*char (-3) t+
  (g:ℂ)^3*tail φ (g,t)/(normalized 1 g φ:ℂ)

lemma tail_shift(g φ t:ℝ)(H:|φ|<π)(G:g∈Icc (-radius) radius):
    (∑'n:ℕ,(sourceI (n+4) g φ:ℂ)*char (-(n:ℤ)-4) t)=(g:ℂ)^4*tail φ (g,t):=by
  unfold tail
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  unfold tailTerm
  rw [actual_tilted_Bessel _ _ _ H]
  simp only [Prod.fst,Prod.snd]
  push_cast
  rw [pow_add]
  ring
lemma actual_sourceS(g φ t:ℝ)(H:|φ|<π)(G:g∈Icc (-radius) radius):
    sourceS g φ t=(sourceI 1 g φ:ℂ)*ratio1 g φ t:=by
  let f:ℕ→ℂ:=fun n=>(sourceI (n+1) g φ:ℂ)*char (-(n:ℤ)-1) t
  have A:Summable (fun n:ℕ=>tailTerm φ n (g,t)):=tail_major.of_norm_bounded (fun n=>tail_bound H n (g,t) ⟨G,mem_univ _⟩)
  have B:Summable (fun n:ℕ=>f (n+3)):=by
    apply (A.mul_left ((g:ℂ)^4)).congr
    intro n
    unfold f tailTerm
    have E:n+3+1=n+4:=by omega
    rw [E,actual_tilted_Bessel _ _ _ H]
    simp only [Prod.fst,Prod.snd]
    push_cast
    rw [pow_add]
    rw [show -((n:ℤ)+3)-1=-(n:ℤ)-4 by ring]
    ring
  have C:Summable f:=(summable_nat_add_iff 3).mp B
  have E:=C.sum_add_tsum_nat_add 3
  have W:(∑'n:ℕ,f (n+3))=(g:ℂ)^4*tail φ (g,t):=by
    rw [←tail_shift g φ t H G]
    apply tsum_congr
    intro n
    unfold f
    congr 2 <;> push_cast <;> ring
  unfold sourceS
  change (∑'n:ℕ,f n)=_
  rw [←E,W]
  unfold ratio1 f
  norm_num [Finset.sum_range_succ]
  simp_rw [actual_tilted_Bessel _ _ _ H]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (norm1_pos g φ H).ne']

#print axioms tail_cont
#print axioms actual_sourceS
end AdS5CFT4.Localization.CurvatureNotebookBessel
