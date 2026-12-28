import AdS5CFT4.Localization.WallHiggsMeasure
/-! The actual repeated highest-weight Higgs-word contractions.
At the two marked points all fields have opposite flavor labels,
so there are precisely two independent Wick bijections. Each
term is a product over the two full sets of labeled fields. -/
noncomputable section
open MeasureTheory
namespace AdS5CFT4.Localization.WallHiggs
open BoundaryMatter

def wickAt{p:ℕ}(ℓ σ:ℝ)(left right:Fin p→ℝ):ℝ:=
  ∑ α:Equiv.Perm (Fin p),∑ β:Equiv.Perm (Fin p),
    (∏ i:Fin p,green ℓ σ (left i-right (α i)))*
    (∏ i:Fin p,green ℓ σ (right i-left (β i)))
def rawWick(ℓ σ δ:ℝ)(p:ℕ):ℝ:=wickAt ℓ σ (fun _ :Fin p=>δ) (fun _=>0)

theorem rawWick_exact{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    rawWick ℓ σ δ p=(p.factorial:ℝ)^2*(-(h σ)^2/ℓ^2)^p:=by
  unfold rawWick wickAt
  simp only [sub_zero,zero_sub,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_const,Fintype.card_perm,nsmul_eq_mul]
  rw [←mul_pow,ordered_pair L σ D]
  ring

def amplitude(ℓ:ℝ)(p:ℕ):ℝ:=(p.factorial:ℝ)^2*(-1)^p/ℓ^(2*p)
theorem raw_factor{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    rawWick ℓ σ δ p=amplitude ℓ p * (h σ)^(2*p):=by
  rw [rawWick_exact L σ D,amplitude]
  rw [show -(h σ)^2/ℓ^2=(-1)*(h σ)^2/ℓ^2 by ring,div_pow,mul_pow,←pow_mul,←pow_mul]
  ring

theorem density_factor{ℓ:ℝ}(L:0<ℓ)(n:ℕ)(η σ:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    weight n η σ*(rawWick ℓ σ δ p:ℂ)=(amplitude ℓ p:ℂ)*weight (n+2*p) η σ:=by
  rw [raw_factor L σ D]
  unfold weight
  push_cast
  rw [pow_add]
  ring

theorem actual_Wick_L1{ℓ:ℝ}(L:0<ℓ){n:ℕ}(N:0<n)(η:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    Integrable (fun σ:ℝ=>weight n η σ*(rawWick ℓ σ δ p:ℂ)):=by
  simp_rw [density_factor L n η _ D p]
  exact (weight_L1 (show 0<n+2*p by omega) η).const_mul _

def twoPoint(n:ℕ)(η ℓ δ:ℝ)(p:ℕ):ℂ:=
  (∫σ,weight n η σ*(rawWick ℓ σ δ p:ℂ))/(∫σ,weight n η σ)

theorem measured_twoPoint{ℓ:ℝ}(L:0<ℓ){n:ℕ}(N:0<n)(η:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    twoPoint n η ℓ δ p=(amplitude ℓ p *ratio n η p:ℝ):=by
  unfold twoPoint
  simp_rw [density_factor L n η _ D p]
  rw [integral_const_mul,measured_partition (show 0<n+2*p by omega),
    measured_partition N,measured_ratio N]
  push_cast
  have G:(gammaWeight n η:ℂ)≠0:=by exact_mod_cast (gammaWeight_pos N η).ne'
  field_simp [G]

theorem wall_spin_one{ℓ:ℝ}(L:0<ℓ)(η:ℝ){δ:ℝ}(D:δ≠0):
    twoPoint 2 η ℓ δ 1=(-(1+η^2)/(6*ℓ^2):ℝ):=by
  rw [measured_twoPoint L (by decide) η D,ratio_one]
  congr 1
  norm_num [amplitude]
  ring

theorem wall_spin_two{ℓ:ℝ}(L:0<ℓ)(η:ℝ){δ:ℝ}(D:δ≠0):
    twoPoint 2 η ℓ δ 2=((1+η^2)*(4+η^2)/(30*ℓ^4):ℝ):=by
  rw [measured_twoPoint L (by decide) η D,ratio_two]
  congr 1
  norm_num [amplitude]
  ring

def normalizedTwoPoint(n:ℕ)(η ℓ δ:ℝ)(p:ℕ):ℂ:=
  twoPoint n η ℓ δ p/(p.factorial:ℂ)^2
theorem paper_normalization{ℓ:ℝ}(L:0<ℓ){n:ℕ}(N:0<n)(η:ℝ){δ:ℝ}(D:δ≠0)(p:ℕ):
    normalizedTwoPoint n η ℓ δ p=((-1)^p*ratio n η p/ℓ^(2*p):ℝ):=by
  rw [normalizedTwoPoint,measured_twoPoint L N η D,amplitude]
  push_cast
  have F:(p.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos p).ne'
  have C:(ℓ:ℂ)≠0:=by exact_mod_cast L.ne'
  field_simp [F,C]

#print axioms rawWick_exact
#print axioms actual_Wick_L1
#print axioms measured_twoPoint
#print axioms paper_normalization
end AdS5CFT4.Localization.WallHiggs
