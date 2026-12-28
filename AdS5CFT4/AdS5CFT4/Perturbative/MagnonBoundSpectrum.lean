import AdS5CFT4.Perturbative.MagnonBoundGeometry

/-! # All-charge one-loop bound magnon, including every simultaneous contact

In relative coordinates the z-wave contains only nonnegative powers of
the suffix factors tⱼ=z+j(1−z)/Q. No division by a Bethe root is used:
vanishing middle factors at p=π produce legitimate eigenfunctions.
All active hole terms cancel pairwise by the affine recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open scoped BigOperators
set_option linter.unusedSimpArgs false

def weight (n : ℕ) (z : ℂ) (j : ℕ) :=z+(j:ℂ)/((n:ℂ)+1)*(1-z)
theorem weight0 (n : ℕ) (z : ℂ) : weight n z 0=z:=by simp [weight]
theorem nonzeroQ (n : ℕ) : (n:ℂ)+1≠0:=by exact_mod_cast (by omega : n+1≠0)
theorem weightQ (n : ℕ) (z : ℂ) : weight n z (n+1)=1:=by simp [weight,nonzeroQ]
theorem affine (n : ℕ) (z : ℂ) (j : ℕ) :
    2*weight n z (j+1)=weight n z j+weight n z (j+2):=by simp only [weight,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat];ring

def psi {n} (z : ℂ) (c : Conf n) :=z^c.left*∏i : Fin n,weight n z (i.val+1)^c.gap i
theorem wave_shift {n} {z : ℂ} (Z : z≠0) (c : Conf n) (a : ℤ) :
    psi z (shift c a)=z^a*psi z c:=by simp only [psi,shift,zpow_add₀ Z];ring

theorem wave_inc {n} (z : ℂ) (c : Conf n) (i : Fin n) :
    psi z (inc c i)=weight n z (i.val+1)*psi z c:=by
  have E (j : Fin n) : weight n z (j.val+1)^(inc c i).gap j=
      weight n z (j.val+1)^c.gap j*(if j=i then weight n z (i.val+1) else 1):=by
    by_cases A : j=i
    · subst j;simp [inc,pow_succ]
    · simp [inc,A]
  simp only [psi,E,Finset.prod_mul_distrib];simp [inc];ring

theorem wave_push {n} {z : ℂ} (Z : z≠0) (c : Conf n) (j : ℕ) (J : j≤n+1) :
    psi z (push j c)=weight n z j*psi z c:=by
  cases j with
  | zero=>simp [push,weight0,wave_shift Z]
  | succ j=>by_cases H : j<n
            · simp [push,H,wave_inc]
            · have E : j=n:=by omega
              subst j;simp [push,weightQ]

theorem all_contacts {n} {z : ℂ} (Z : z≠0) (c : Conf n) (i : Fin n) (I : 0<c.gap i) :
    2*psi z c-psi z (holeL c i)-psi z (holeR c i)=0:=by
  have K:=i.isLt
  have E:=wave_push Z (dec c i) (i.val+1) (by omega)
  rw [undo c i I] at E
  rw [holeL,holeR,wave_push Z _ _ (by omega),wave_push Z _ _ (by omega),E,←mul_assoc,affine]
  ring

theorem cluster_eigen {n} {z : ℂ} (Z : z≠0) (c : Conf n) :
    lap (psi z) c=((2-z-z⁻¹)/((n:ℂ)+1))*psi z c:=by
  unfold lap
  rw [Finset.sum_eq_zero (fun i _=>by split_ifs with H;exact all_contacts Z c i H;rfl),
    add_zero,outerL,outerR,wave_push Z _ _ (by omega),wave_push Z _ _ (by omega),wave_shift Z]
  simp only [zpow_neg_one,weight,Nat.cast_one]
  field_simp [nonzeroQ n,Z]
  ring

theorem phase_eigen (p : ℝ) : 2-phase p-(phase p)⁻¹=((4*Real.sin (p/2)^2:ℝ):ℂ):=by
  have T : 2-2*Real.cos p=4*Real.sin (p/2)^2:=by
    have E : Real.cos p=2*Real.cos (p/2)^2-1:=by convert Real.cos_two_mul (p/2) using 2;ring
    rw [E];linarith [Real.sin_sq_add_cos_sq (p/2)]
  rw [←negative_marker,show 2-phase p-phase (-p)=2-(phase p+phase (-p)) by ring,cosphase,←T];push_cast;ring

theorem planar_one_loop {n} (p : ℝ) (c : Conf n) :
    2*lap (psi (phase p)) c=(((8*Real.sin (p/2)^2/((n:ℝ)+1):ℝ):ℂ))*psi (phase p) c:=by
  rw [cluster_eigen (z:=phase p) (Complex.exp_ne_zero _) c,phase_eigen];push_cast;ring

theorem nonzero_wave (n : ℕ) (z : ℂ) : psi z (⟨0,fun _ : Fin n=>0⟩)=1:=by simp [psi]

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.planar_one_loop
