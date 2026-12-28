import AdS5CFT4.Localization.SurfaceBubbleUVNeutral
/-! Selected mixed charge-one cubic response of the same arbitrary
Levi geometry. The original O₃,₁ has two cross-contractions of
2 Φ²Φbar and four spectator contractions of −Φ Σφ_a².
The relative pair kernel/sign/normalization is the same named
α=0 semiclassical input as Neutral, with no same-charge
contracting mode inserted. The actual color trace is weighted
by the literal diagonal classical residue. -/
noncomputable section
open Finset Real Filter Matrix
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleUV
variable {m:ℕ}

theorem marked_trace(n:Fin m → ℕ)(w:Slot n → ℂ)(B C:Matrix (Slot n) (Slot n) ℂ):
    Matrix.trace (Matrix.diagonal w*B*C)=∑i:Slot n,∑j:Slot n,w i*B i j*C j i:=by
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  change (Matrix.diagonal w*B*C) i i=∑j,w i*B i j*C j i
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul]

def weightedOff(n:Fin m → ℕ)(w:Fin m → ℂ):ℂ:=
    ∑l:Fin m,(n l:ℂ)*((rank n:ℂ)-n l)*w l

theorem weighted_count(n:Fin m → ℕ)(w:Fin m → ℂ):
    ∑i:Slot n,∑j:Slot n,w i.1*(off n i j:ℂ)=weightedOff n w:=by
  simp_rw [←mul_sum,←Complex.ofReal_sum,count_row,Fintype.sum_sigma]
  unfold weightedOff
  simp [Complex.ofReal_sub,mul_comm,mul_left_comm]

def weightedSplit(n:Fin m → ℕ)(w:Fin m → ℂ)
    (mass:Slot n → Slot n → ℝ)(g r t:ℝ):ℂ:=
    ∑i:Slot n,∑j:Slot n,w i.1*((off n i j:ℂ)*SurfacePointSplit.difference (mass i j) g r t 0)

theorem weighted_limit(n:Fin m → ℕ)(w:Fin m → ℂ)(mass:Slot n → Slot n → ℝ)
    (H:∀i j,1 < mass i j)(g r:ℝ):
    Tendsto (weightedSplit n w mass g r) (𝓝[>] (0:ℝ))
      (𝓝 (((-g^2/(16*π^2*r^2):ℝ):ℂ)*weightedOff n w)):=by
  rw [←weighted_count]
  unfold weightedSplit
  simp_rw [mul_sum]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have T:=((SurfacePointSplit.coincident (show 0 < mass i j by linarith [H i j]) g r).const_mul (off n i j:ℂ)).const_mul (w i.1)
  convert T using 1
  ring

def classical31(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ):ℂ:=
    (∑l:Fin m,(n l:ℂ)*((radial (X l) (Y l):ℝ):ℂ)*zz (X l) (Y l))/
      ((sqrt (2:ℝ):ℂ)*(r:ℂ)^3)

def cubicMatrix(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ):ℂ:=
    let A:=SurfaceGauge.phi n (fun i=>zz (X i) (Y i)) (r:ℂ)
    2*Matrix.trace (A*A*A.conjTranspose)

theorem actual_cubic_matrix(n:Fin m → ℕ)(X Y:Fin m → ℝ)(r:ℝ)(R:0 < r):
    cubicMatrix n X Y r=classical31 n X Y r:=by
  unfold cubicMatrix classical31 SurfaceGauge.phi
  dsimp only
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  have E(i:Slot n):
      (zz (X i.1) (Y i.1)/((sqrt (2:ℝ):ℂ)*(r:ℂ)))*
        (zz (X i.1) (Y i.1)/((sqrt (2:ℝ):ℂ)*(r:ℂ)))*
          star (zz (X i.1) (Y i.1)/((sqrt (2:ℝ):ℂ)*(r:ℂ)))=
        (zz (X i.1) (Y i.1))*((radial (X i.1) (Y i.1):ℝ):ℂ)/
          (2*(sqrt (2:ℝ):ℂ)*(r:ℂ)^3):=by
    rw [mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_div,Complex.normSq_mul,
      Complex.normSq_ofReal,Complex.normSq_ofReal,←pow_two,sq_sqrt (by norm_num:0 ≤ (2:ℝ)),←pow_two]
    have Q:Complex.normSq (zz (X i.1) (Y i.1))=radial (X i.1) (Y i.1):=by
      change X i.1*X i.1+Y i.1*Y i.1=X i.1^2+Y i.1^2
      ring
    rw [Q]
    push_cast
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast R.ne',
      show (sqrt (2:ℝ):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
    <;>ring
  simp only [Pi.mul_apply,Pi.star_apply]
  simp_rw [E,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  ring

def correction31(n:Fin m → ℕ)(X Y:Fin m → ℝ)(g r:ℝ):ℂ:=
    (-16*(π:ℂ)^2/((sqrt (2:ℝ):ℂ)*(r:ℂ)*(rank n:ℂ)*(g:ℂ)^2))*
      (((-g^2/(16*π^2*r^2):ℝ):ℂ)*weightedOff n (fun i=>zz (X i) (Y i)))

theorem correction31_exact(n:Fin m → ℕ)(X Y:Fin m → ℝ)(g r:ℝ)
    (N:0 < rank n)(G:g ≠ 0)(R:0 < r):
    correction31 n X Y g r=weightedOff n (fun i=>zz (X i) (Y i))/
      ((sqrt (2:ℝ):ℂ)*(r:ℂ)^3*(rank n:ℂ)):=by
  unfold correction31
  push_cast
  field_simp [show (g:ℂ) ≠ 0 by exact_mod_cast G,show (r:ℂ) ≠ 0 by exact_mod_cast R.ne',
    show (rank n:ℂ) ≠ 0 by exact_mod_cast N.ne',show (π:ℂ) ≠ 0 by exact_mod_cast pi_ne_zero]
  <;>ring

theorem cubic_center_dictionary(n:Fin m → ℕ)(a X Y:Fin m → ℝ)(g r:ℝ)
    (N:0 < rank n)(G:g ≠ 0)(R:0 < r)(W:∀i,(a i)^2=(n i:ℝ)/rank n)
    (C:∑i:Fin m,(n i:ℂ)*zz (X i) (Y i)=0):
    read31 (rank n) a X Y/(r:ℂ)^3=classical31 n X Y r+correction31 n X Y g r:=by
  rw [read31_simple,correction31_exact n X Y g r N G R]
  unfold coeff31 classical31 weightedOff
  simp_rw [W]
  push_cast
  simp_rw [mul_sum,sum_div,←sum_add_distrib]
  have E(i:Fin m):
      (rank n:ℂ)/(sqrt (2:ℝ):ℂ)*((n i:ℂ)/(rank n:ℂ)*
        ((radial (X i) (Y i):ℝ):ℂ)-
        (n i:ℂ)/(rank n:ℂ)*(n i:ℂ)/(rank n:ℂ)+
        (n i:ℂ)/(rank n:ℂ)/2)*zz (X i) (Y i)/(r:ℂ)^3=
        ((n i:ℂ)*((radial (X i) (Y i):ℝ):ℂ)*zz (X i) (Y i))/((sqrt (2:ℝ):ℂ)*(r:ℂ)^3)+
        ((n i:ℂ)*((rank n:ℂ)-n i)*zz (X i) (Y i))/((sqrt (2:ℝ):ℂ)*(r:ℂ)^3*(rank n:ℂ))-
        ((n i:ℂ)*zz (X i) (Y i))/(2*(sqrt (2:ℝ):ℂ)*(r:ℂ)^3):=by
    field_simp [show (rank n:ℂ) ≠ 0 by exact_mod_cast N.ne']
    <;>ring
  have F(i:Fin m):
      (rank n:ℂ)/(sqrt (2:ℝ):ℂ)*((n i:ℂ)/(rank n:ℂ)*
        (((radial (X i) (Y i):ℝ):ℂ)-(n i:ℂ)/(rank n:ℂ)+1/2)*zz (X i) (Y i))/(r:ℂ)^3=
      ((n i:ℂ)*((radial (X i) (Y i):ℝ):ℂ)*zz (X i) (Y i))/((sqrt (2:ℝ):ℂ)*(r:ℂ)^3)+
        ((n i:ℂ)*((rank n:ℂ)-n i)*zz (X i) (Y i))/((sqrt (2:ℝ):ℂ)*(r:ℂ)^3*(rank n:ℂ))-
        ((n i:ℂ)*zz (X i) (Y i))/(2*(sqrt (2:ℝ):ℂ)*(r:ℂ)^3):=by
    rw [←E]
    ring
  simp_rw [F,sum_sub_distrib,←sum_div,C,zero_div,sub_zero]

def finiteRead31(n:Fin m → ℕ)(X Y:Fin m → ℝ)(mass:Slot n → Slot n → ℝ)(g r t:ℝ):ℂ:=
    cubicMatrix n X Y r+
      (-16*(π:ℂ)^2/((sqrt (2:ℝ):ℂ)*(r:ℂ)*(rank n:ℂ)*(g:ℂ)^2))*
      weightedSplit n (fun i=>zz (X i) (Y i)) mass g r t

theorem actual_read31_limit(n:Fin m → ℕ)(a X Y:Fin m → ℝ)(mass:Slot n → Slot n → ℝ)
    (H:∀i j,1 < mass i j)(g r:ℝ)(N:0 < rank n)(G:g ≠ 0)(R:0 < r)
    (W:∀i,(a i)^2=(n i:ℝ)/rank n)(C:∑i:Fin m,(n i:ℂ)*zz (X i) (Y i)=0):
    Tendsto (finiteRead31 n X Y mass g r) (𝓝[>] (0:ℝ)) (𝓝 (read31 (rank n) a X Y/(r:ℂ)^3)):=by
  have E: Tendsto (finiteRead31 n X Y mass g r) (𝓝[>] (0:ℝ)) (𝓝 (cubicMatrix n X Y r+correction31 n X Y g r)):=
    (tendsto_const_nhds.add ((weighted_limit n (fun i=>zz (X i) (Y i)) mass H g r).const_mul _))
  rw [actual_cubic_matrix n X Y r R,←cubic_center_dictionary n a X Y g r N G R W C] at E
  exact E

#print axioms actual_cubic_matrix
#print axioms weighted_limit
#print axioms actual_read31_limit
end AdS5CFT4.Localization.SurfaceBubbleUV
