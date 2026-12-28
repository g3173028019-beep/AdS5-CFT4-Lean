import AdS5CFT4.Moduli.TorusCenterTheta
import AdS5CFT4.Moduli.TorusCenterAction

/-! CP consistency of this explicit spin-T4 flux family. On these
diagonal backgrounds charge conjugation reverses both Cartan
charges and a reflection of one flux plane reverses one back, so
CP sends (m,n) to (-m,n). The selected integer p center counterterm
is exp(2π i p M P/N), where M,P are the two center flux integers.
This is the arithmetic obstruction for these actual backgrounds,
not a classification of all local counterterms on arbitrary
four-manifolds or a construction of the quantum partition function. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Complex Matrix Finset
open scoped BigOperators

theorem total_neg {N:ℕ}(m:Fin N→ℤ):total (-m)= -total m:=by
  unfold total
  simp [Pi.neg_apply,sum_neg_distrib]

theorem pair_neg_left {N:ℕ}(m n:Fin N→ℤ):
    pairInt (-m) n= -pairInt m n:=by
  unfold pairInt
  simp [Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem CP_number {N:ℕ}(hp:0<N)(m n:Fin N→ℤ):
    nonintegerNumber (-m) n= -nonintegerNumber m n:=by
  rw [actual_fractional_number hp,actual_fractional_number hp,pair_neg_left,total_neg]
  push_cast;ring

def counterterm {N:ℕ}(p:ℤ)(m n:Fin N→ℤ):ℂ:=
  phase ((p:ℝ)*(total m:ℝ)*(total n:ℝ)/(N:ℝ)) 1

def dressed {N:ℕ}(θ:ℝ)(p:ℤ)(m n:Fin N→ℤ):ℂ:=
    thetaWeight θ (nonintegerNumber m n)*counterterm p m n

theorem dressed_ne_zero {N:ℕ}(θ:ℝ)(p:ℤ)(m n:Fin N→ℤ):
    dressed θ p m n≠0:=mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem weight_pi (q:ℝ):thetaWeight Real.pi q=phase (q/2) 1:=by
  unfold thetaWeight phase
  congr 1
  push_cast;ring

theorem dressed_pi {N:ℕ}(p:ℤ)(m n:Fin N→ℤ):
    dressed Real.pi p m n=phase
      (nonintegerNumber m n/2+(p:ℝ)*(total m:ℝ)*(total n:ℝ)/(N:ℝ)) 1:=by
  rw [dressed,weight_pi,counterterm,←phase_add_charge]

theorem CP_ratio_pi {N:ℕ}(hp:0<N)(p:ℤ)(m n:Fin N→ℤ):
    dressed Real.pi p (-m) n=dressed Real.pi p m n*
      phase ((((1-2*p)*total m*total n:ℤ):ℝ)/(N:ℝ)) 1:=by
  rw [dressed_pi,dressed_pi,←phase_add_charge,CP_number hp,total_neg]
  push_cast
  have Q:=actual_fractional_number hp m n
  have E: -nonintegerNumber m n/2+(p:ℝ)*(-(total m:ℝ))*(total n:ℝ)/(N:ℝ)=
      nonintegerNumber m n/2+(p:ℝ)*(total m:ℝ)*(total n:ℝ)/(N:ℝ)+
      (1-2*(p:ℝ))*(total m:ℝ)*(total n:ℝ)/(N:ℝ) + ((-(pairInt m n):ℤ):ℝ):=by
    rw [Q]
    push_cast;ring
  rw [E,phase_add_charge,phase_integer,mul_one]

theorem dressed_zero {N:ℕ}(p:ℤ)(m n:Fin N→ℤ):
    dressed 0 p m n=counterterm p m n:=by simp [dressed,thetaWeight]

theorem CP_ratio_zero {N:ℕ}(p:ℤ)(m n:Fin N→ℤ):
    dressed 0 p (-m) n=dressed 0 p m n*
      phase ((((-2*p)*total m*total n:ℤ):ℝ)/(N:ℝ)) 1:=by
  rw [dressed_zero,dressed_zero,counterterm,counterterm,←phase_add_charge,total_neg]
  congr 2
  push_cast;ring

theorem phase_int_div_order {N:ℕ}(hp:0<N)(p:ℤ):
    phase ((p:ℝ)/(N:ℝ)) 1=1 ↔ (N:ℤ)∣p:=by
  constructor
  · intro h
    unfold phase at h
    obtain ⟨n,H⟩:=Complex.exp_eq_one_iff.mp h
    have E:=congrArg Complex.im H
    simp [Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.div_re] at E
    have D:(N:ℝ)≠0:=by exact_mod_cast hp.ne'
    field_simp [D] at E
    refine ⟨n,?_⟩
    exact_mod_cast E
  · rintro ⟨n,rfl⟩
    have E:(((N:ℤ)*n:ℤ):ℝ)/(N:ℝ)=(n:ℝ):=by
      push_cast
      field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne']
    rw [E,phase_integer]

theorem phase_all_iff (N:ℕ)(k:ℤ):
    (∀m n:Fin (N+1)→ℤ,phase (((k*total m*total n:ℤ):ℝ)/((N+1:ℕ):ℝ)) 1=1) ↔
      ((N+1:ℕ):ℤ)∣k:=by
  constructor
  · intro H
    have h:=H (unitFlux N) (unitFlux N)
    simp only [unit_total,mul_one] at h
    exact (phase_int_div_order (Nat.succ_pos N) k).mp h
  · intro hk m n
    exact (phase_int_div_order (Nat.succ_pos N) _).mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk _) _)

private theorem cancel_ratio {a b:ℂ}(ha:a≠0):a*b=a ↔ b=1:=by
  constructor
  · intro h
    exact mul_left_cancel₀ ha (h.trans (mul_one a).symm)
  · rintro rfl
    exact mul_one a

theorem CP_pi_all_iff (N:ℕ)(p:ℤ):
    (∀m n:Fin (N+1)→ℤ,dressed Real.pi p (-m) n=dressed Real.pi p m n) ↔
      ((N+1:ℕ):ℤ)∣(1-2*p):=by
  rw [←phase_all_iff N]
  constructor
  · intro H m n
    have e:=H m n
    rw [CP_ratio_pi (Nat.succ_pos N)] at e
    exact (cancel_ratio (dressed_ne_zero Real.pi p m n)).mp e
  · intro H m n
    rw [CP_ratio_pi (Nat.succ_pos N),H m n,mul_one]

theorem CP_zero_all_iff (N:ℕ)(p:ℤ):
    (∀m n:Fin (N+1)→ℤ,dressed 0 p (-m) n=dressed 0 p m n) ↔
      ((N+1:ℕ):ℤ)∣(-2*p):=by
  rw [←phase_all_iff N]
  constructor
  · intro H m n
    have e:=H m n
    rw [CP_ratio_zero] at e
    exact (cancel_ratio (dressed_ne_zero 0 p m n)).mp e
  · intro H m n
    rw [CP_ratio_zero,H m n,mul_one]

theorem even_rank_obstruction (N:ℕ)(h:Even (N+1))(p:ℤ):
    ¬∀m n:Fin (N+1)→ℤ,dressed Real.pi p (-m) n=dressed Real.pi p m n:=by
  rw [CP_pi_all_iff]
  intro q
  obtain ⟨k,hk⟩:=h
  have E:(2:ℤ)∣((N+1:ℕ):ℤ):=⟨(k:ℤ),by exact_mod_cast (by omega : N+1=2*k)⟩
  have H:=dvd_trans E q
  omega

theorem odd_rank_scheme (N:ℕ)(h:Odd (N+1)):
    ∃p:ℤ,∀m n:Fin (N+1)→ℤ,dressed Real.pi p (-m) n=dressed Real.pi p m n:=by
  obtain ⟨k,hk⟩:=h
  refine ⟨-(k:ℤ),?_⟩
  rw [CP_pi_all_iff]
  refine ⟨1,?_⟩
  have E:((N+1:ℕ):ℤ)=2*(k:ℤ)+1:=by exact_mod_cast hk
  omega

theorem no_common_scheme (N:ℕ)(hp:0<N)(p:ℤ):
    ¬((∀m n:Fin (N+1)→ℤ,dressed 0 p (-m) n=dressed 0 p m n) ∧
      (∀m n:Fin (N+1)→ℤ,dressed Real.pi p (-m) n=dressed Real.pi p m n)):=by
  rw [CP_zero_all_iff,CP_pi_all_iff]
  rintro ⟨a,b⟩
  have K:((N+1:ℕ):ℤ)∣1:=by
    convert dvd_sub b a using 1 <;>ring
  have E:=Int.le_of_dvd (by norm_num:0<(1:ℤ)) K
  omega

#print axioms CP_ratio_pi
#print axioms phase_int_div_order
#print axioms CP_pi_all_iff
#print axioms even_rank_obstruction
#print axioms odd_rank_scheme
#print axioms no_common_scheme
end AdS5CFT4.Moduli.TorusCenter
