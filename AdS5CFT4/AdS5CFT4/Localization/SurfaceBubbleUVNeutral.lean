import AdS5CFT4.Localization.SurfaceBubbleUVReadout
import AdS5CFT4.Localization.SurfacePointSplit
/-! Independent arbitrary-Levi leading field-theory neutral
response. Reuse the previously true separated 4d propagation
kernel for each distinct offblock color and the original
renormalized sign convention; measure each actual finite sum.
-/
noncomputable section
open Finset Real Filter Matrix
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleUV
variable {m:ℕ}

abbrev Slot(n:Fin m → ℕ):=SurfaceGauge.Slot n
def rank(n:Fin m → ℕ):ℝ:=∑i:Fin m,(n i:ℝ)
def off(n:Fin m → ℕ)(i j:Slot n):ℝ:=if i.1=j.1 then 0 else 1

theorem count_row(n:Fin m → ℕ)(i:Slot n):
    ∑j:Slot n,off n i j=rank n-(n i.1:ℝ):=by
  have E(j:Slot n):off n i j=1-(if j.1=i.1 then 1 else 0):=by
    unfold off
    by_cases H:j.1=i.1
    · simp [H]
    · simp [H,Ne.symm H]
  simp_rw [E,sum_sub_distrib,Fintype.sum_sigma]
  simp [rank]
  have F(l:Fin m):((#(if l=i.1 then (univ:Finset (Fin (n l))) else ∅)):ℝ)=if l=i.1 then (n l:ℝ) else 0:=by by_cases Z:l=i.1 <;>simp [Z]
  simp_rw [F]
  rw [sum_eq_single i.1]
  · simp
  · intro l _ L;simp [L]
  · simp

theorem total_off(n:Fin m → ℕ):
    ∑i:Slot n,∑j:Slot n,off n i j=∑l:Fin m,(n l:ℝ)*(rank n-n l):=by
  simp_rw [count_row,Fintype.sum_sigma]
  simp [mul_sub,sum_sub_distrib]

def traceSplit(n:Fin m → ℕ)(mass:Slot n → Slot n → ℝ)(g r t:ℝ):ℂ:=
    ∑i:Slot n,∑j:Slot n,(off n i j:ℂ)*SurfacePointSplit.difference (mass i j) g r t 0

theorem actual_split_limit(n:Fin m → ℕ)(mass:Slot n → Slot n → ℝ)(H:∀i j,1 < mass i j)(g r:ℝ):
    Tendsto (traceSplit n mass g r) (𝓝[>] (0:ℝ))
      (𝓝 (((-g^2/(16*π^2*r^2))*(∑l:Fin m,(n l:ℝ)*(rank n-n l)):ℝ):ℂ)):=by
  rw [←total_off]
  unfold traceSplit
  rw [mul_sum,Complex.ofReal_sum]
  simp_rw [mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  rw [mul_comm ((-g^2/(16*π^2*r^2):ℝ):ℂ)]
  exact (SurfacePointSplit.coincident (show 0 < mass i j by linarith [H i j]) g r).const_mul (off n i j:ℂ)

def correction(n:Fin m → ℕ)(g r:ℝ):ℝ:=
    -(16*π^2/(sqrt 6*rank n*g^2))*
      ((-g^2/(16*π^2*r^2))*(∑l:Fin m,(n l:ℝ)*(rank n-n l)))

theorem correction_exact(n:Fin m → ℕ)(N:0 < rank n)(g r:ℝ)(G:g ≠ 0)(R:0 < r):
    correction n g r=(∑l:Fin m,(n l:ℝ)*(1-(n l:ℝ)/rank n))/(sqrt 6*r^2):=by
  have E:(∑l:Fin m,(n l:ℝ)*(rank n-n l))=
      rank n*(∑l:Fin m,(n l:ℝ)*(1-(n l:ℝ)/rank n)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    field_simp [N.ne'] <;> ring
  unfold correction
  rw [E]
  field_simp [G,R.ne',N.ne',pi_ne_zero,show sqrt (6:ℝ) ≠ 0 by positivity] <;> ring

def classical(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ):ℝ:=
    2/(sqrt 6*r^2)*∑l:Fin m,(n l:ℝ)*(X l^2+Y l^2)

def physicalClassical(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ):ℝ:=
    let A:=SurfaceGauge.phi n (fun i=>zz (X i) (Y i)) (r:ℂ)
    (4/sqrt 6)*(Matrix.trace (A*A.conjTranspose)).re

theorem actual_classical(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ)(R:0 < r):
    physicalClassical n X Y r=classical n X Y r:=by
  unfold physicalClassical classical SurfaceGauge.phi
  dsimp only
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  have E(i:Slot n):Complex.normSq (zz (X i.1) (Y i.1)/((sqrt (2:ℝ):ℂ)*(r:ℂ)))=
      (X i.1^2+Y i.1^2)/(2*r^2):=by
    rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤2),←pow_two]
    congr 1
    change X i.1*X i.1+Y i.1*Y i.1=X i.1^2+Y i.1^2
    ring
  simp_rw [E,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp [R.ne',show sqrt (6:ℝ) ≠ 0 by positivity]
  ring

theorem neutral_readout(n:Fin m → ℕ)(a X Y:Fin m → ℝ)(N:0 < rank n)(g r:ℝ)(G:g ≠ 0)(R:0 < r)
    (W:∀i,(a i)^2=(n i:ℝ)/rank n):
    read20 (rank n) a X Y/r^2=classical n X Y r+correction n g r:=by
  rw [read20_simple,correction_exact n N g r G R]
  unfold classical coeff20 radial
  simp_rw [W]
  rw [mul_sum,sum_div,mul_sum,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp [N.ne',R.ne',show sqrt (6:ℝ)≠ 0 by positivity] <;> ring

def finiteRead(n:Fin m → ℕ)(X Y:Fin m → ℝ)(mass:Slot n → Slot n → ℝ)(g r t:ℝ):ℝ:=
    physicalClassical n X Y r-(16*π^2/(sqrt 6*rank n*g^2))*(traceSplit n mass g r t).re

theorem physical_neutral_limit(n:Fin m → ℕ)(a X Y:Fin m → ℝ)(N:0 < rank n)(mass:Slot n → Slot n → ℝ)
    (H:∀i j,1 < mass i j)(g r:ℝ)(G:g ≠ 0)(R:0 < r)(W:∀i,(a i)^2=(n i:ℝ)/rank n):
    Tendsto (finiteRead n X Y mass g r) (𝓝[>] (0:ℝ))
      (𝓝 (read20 (rank n) a X Y/r^2)):=by
  have E: Tendsto (fun t=>(traceSplit n mass g r t).re) (𝓝[>] (0:ℝ))
      (𝓝 ((-g^2/(16*π^2*r^2))*(∑l:Fin m,(n l:ℝ)*(rank n-n l)))):=by
    have F:=actual_split_limit n mass H g r
    have J:ContinuousAt Complex.re (((-g^2/(16*π^2*r^2))*(∑l:Fin m,(n l:ℝ)*(rank n-n l)):ℝ):ℂ):=Complex.continuous_re.continuousAt
    exact J.tendsto.comp F
  have J:= (tendsto_const_nhds (x:=physicalClassical n X Y r)).sub
    (E.const_mul (16*π^2/(sqrt 6*rank n*g^2)))
  rw [neutral_readout n a X Y N g r G R W]
  have E0:physicalClassical n X Y r-16*π^2/(sqrt 6*rank n*g^2)*
      ((-g^2/(16*π^2*r^2))*(∑l:Fin m,(n l:ℝ)*(rank n-n l)))=classical n X Y r+correction n g r:=by
    rw [actual_classical n X Y r R]
    unfold correction;ring
  rw [←E0]
  exact J

#print axioms physical_neutral_limit
#print axioms actual_classical
#print axioms actual_split_limit
#print axioms neutral_readout
end AdS5CFT4.Localization.SurfaceBubbleUV
