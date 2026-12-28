import AdS5CFT4.SUSY.TwistFourSpinTower

/-! # Exact all-angular-momenta tree square at first twist
In the nondegenerate twist-four singlet sector the one-loop log² cut
weights are a_l^(0) gamma_l²/8. Each further inverse collinear-Casimir
eigenvalue is summed here without a numerical truncation. The nth disk
Taylor coefficient has a finite harmonic-number form. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open TwistFour Hahn

def eigen (l:ℕ):ℝ:=(l+1:ℝ)*(l+6)
theorem eigen_pos (l:ℕ):0<eigen l:=by unfold eigen;positivity
def charge (l:ℕ):ℝ:=6/(5*eigen l)
theorem charge_pos (l:ℕ):0<charge l:=by unfold charge;positivity [eigen_pos l]
theorem charge_le (l:ℕ):charge l≤1:=by
  unfold charge;apply (div_le_one (by positivity [eigen_pos l])).mpr
  unfold eigen;nlinarith only [Nat.cast_nonneg (α:=ℝ) l,sq_nonneg (l:ℝ)]

def cutRow (n i:ℕ):ℝ:=charge (2*i)*row n i
def coef (n:ℕ):ℝ:=∑i∈range (n+1),cutRow n i
def harmonic:ℕ→ℝ | 0=>1/3 | n+1=>harmonic n+1/(n+4:ℝ)
def closed (n:ℕ):ℝ:=12*(n+2:ℝ)*(n+3)*harmonic n/((n+4:ℝ)*(n+5)*(n+6))

theorem eig_entry (l j:ℕ):
    ((j+1:ℝ)*(2*l+j+8))*entry l (j+1)=(l+j+4:ℝ)^2*entry l j:=by
  unfold entry
  rw [show l+(j+1)+3=l+j+3+1 by omega,show 2*l+(j+1)+7=2*l+j+7+1 by omega,
    fs (l+j+3),fs (2*l+j+7),fs j];push_cast
  field_simp [(fp _).ne'];ring

theorem eig_row (n i:ℕ):eigen (n+1)*row (n+1) i-(n+4:ℝ)^2*row n i=eigen (2*i)*row (n+1) i:=by
  by_cases h:2*i≤n
  · have k:=eig_entry (2*i) (n-2*i)
    simp only [row,if_pos h,if_pos (show 2*i≤n+1 by omega)]
    rw [show n+1-2*i=n-2*i+1 by omega]
    have sub:(↑(n-2*i):ℝ)=(n:ℝ)-2*i:=by rw [Nat.cast_sub h];push_cast;rfl
    unfold eigen;push_cast at k ⊢;rw [sub] at k
    linear_combination k
  · by_cases p:2*i≤n+1
    · have e:n+1=2*i:=by omega
      simp only [row,if_neg h,if_pos p,mul_zero,sub_zero,e]
    · simp only [row,if_neg h,if_neg p,mul_zero,sub_zero]

theorem point_rec (n i:ℕ):eigen (n+1)*cutRow (n+1) i-(n+4:ℝ)^2*cutRow n i=(6/5:ℝ)*row (n+1) i:=by
  unfold cutRow charge;have h:=eig_row n i
  field_simp [(eigen_pos (2*i)).ne'];linear_combination h

theorem recurrence (n:ℕ):eigen (n+1)*coef (n+1)-(n+4:ℝ)^2*coef n=(6/5:ℝ)*carry 0 (n+1):=by
  have E:coef n=∑i∈range (n+2),cutRow n i:=by
    rw [sum_range_succ];unfold coef;simp [cutRow,row,show ¬2*(n+1)≤n by omega]
  rw [E,coef,←total,mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl (fun i _↦point_rec n i)

theorem carry_zero (n:ℕ):carry 0 n=10*(n+1:ℝ)*(n+2)/((n+4:ℝ)*(n+5)):=by
  unfold carry;simp only [Nat.zero_add,Nat.mul_zero,Nat.cast_zero,zero_add]
  rw [show n+5=n+4+1 by omega,fs (n+4),show n+4=n+3+1 by omega,fs (n+3),
    show n+3=n+2+1 by omega,fs (n+2),show n+2=n+1+1 by omega,fs (n+1),fs n]
  push_cast;field_simp [(fp _).ne'];ring

theorem closed_rec (n:ℕ):eigen (n+1)*closed (n+1)-(n+4:ℝ)^2*closed n=(6/5:ℝ)*carry 0 (n+1):=by
  rw [carry_zero];unfold eigen closed;rw [harmonic];push_cast;field_simp;ring

theorem exact_coef (n:ℕ):coef n=closed n:=by
  induction n with
  | zero=>norm_num [coef,cutRow,charge,eigen,row,entry,fac,closed,harmonic]
  | succ n ih=>
    have X:=recurrence n;rw [ih] at X
    apply (mul_left_cancel₀ (eigen_pos (n+1)).ne');linarith only [X,closed_rec n]

theorem square_weight (l:ℕ):charge l*head l=disconnected l*(gammaSG l)^2/8:=by
  calc _=(-(5:ℝ)*charge l)*(disconnected l*gammaSG l/2):=by rw [natural_weight];ring
       _=_:=by unfold charge gammaSG eigen;field_simp;ring

#print axioms exact_coef
end AdS5CFT4.SUSY.OneLoopLC
