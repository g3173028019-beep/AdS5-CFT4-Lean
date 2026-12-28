import AdS5CFT4.Perturbative.SL2GeneralBetheGrid
/-! # Converse: all distinct ordered real rational SL(2) roots lie on the grid.
The original complex equation supplies a true integer lattice;
strict ordering implies consecutive phase spacing at least π,
hence the offset is nondecreasing. The actual phase endpoint bounds
force each offset into Fin(L−1). No assertion about complex roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.General
open Complex Real Finset

theorem sign_square(n:ℕ):((-1:ℂ)^n)^2=1:=by rw [←pow_mul,mul_comm n 2,pow_mul];norm_num

theorem actual_phase_lattice {n:ℕ}(L:ℕ)(r:Fin n→ℝ)(i:Fin n)(H:rationalBethe L r i):
    ∃z:ℤ,phase L r (r i)=π*((i.val:ℝ)+(z:ℝ)+(3-(n:ℝ)-L)/2):=by
  have A:=(actual_general_quantization L r i).mp H
  have E:Complex.exp (-(2*phase L r (r i):ℝ)*I)=(-1:ℂ)^(n+1+L):=by
    calc
      _=(Complex.exp (-(2*phase L r (r i):ℝ)*I)*(-1:ℂ)^L)*(-1:ℂ)^L:=by
        rw [mul_assoc,←pow_two,sign_square,mul_one]
      _=_:=by rw [A,←pow_add]
  have X:Complex.exp (-(2*phase L r (r i):ℝ)*I)=Complex.exp (((n+1+L:ℕ):ℂ)*(π*I)):=by
    rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]
    exact E
  obtain ⟨m,M⟩:=Complex.exp_eq_exp_iff_exists_int.mp X
  have J:=congrArg Complex.im M
  push_cast at J
  norm_num [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re] at J
  refine ⟨-m-(i.val:ℤ)-2,?_⟩
  push_cast
  linear_combination -J/2

theorem lattice_offsets_monotone {n L:ℕ}(HL:2≤L)(r:Fin (n+1)→ℝ)(R:StrictMono r)
    (z:Fin (n+1)→ℤ)(Z:∀i,phase L r (r i)=π*((i.val:ℝ)+(z i:ℝ)+(3-((n+1:ℕ):ℝ)-L)/2)):
    Monotone z:=by
  apply Fin.monotone_iff_le_succ.2
  intro i
  have H:i.castSucc < i.succ:=by exact Fin.castSucc_lt_succ
  have E:=(phase_strict HL r) (R H)
  rw [Z,Z] at E
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ] at E
  by_contra! K
  have V:z i.succ+1≤z i.castSucc:=by omega
  have W:(z i.succ:ℝ)+1≤z i.castSucc:=by exact_mod_cast V
  have D:=mul_le_mul_of_nonneg_left W Real.pi_pos.le
  linarith

theorem grid_target_injective {n L:ℕ}(k h:Fin n→Fin (L-1))
    (H:∀i,target (gridOffset k) i=target (gridOffset h) i):k=h:=by
  funext i
  apply Fin.ext
  have E:=H i
  unfold target gridOffset at E
  have P:((k i).val:ℝ)=(h i).val:=by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  exact_mod_cast P

theorem every_sorted_real_grid_succ {n L:ℕ}(HL:2≤L)(r:Fin (n+1)→ℝ)(R:StrictMono r)
    (H:∀i,rationalBethe L r i):
    ∃!k:Fin (n+1)→Fin (L-1),Monotone k ∧ ∀i,phase L r (r i)=target (gridOffset k) i:=by
  let z:Fin (n+1)→ℤ:=fun i=>Classical.choose (actual_phase_lattice L r i (H i))
  have Z(i:Fin (n+1)):phase L r (r i)=π*((i.val:ℝ)+(z i:ℝ)+(3-((n+1:ℕ):ℝ)-L)/2):=
    Classical.choose_spec (actual_phase_lattice L r i (H i))
  have Zm:=lattice_offsets_monotone HL r R z Z
  let a:Fin (n+1)→ℝ:=fun i=>(z i:ℝ)+1-(L:ℝ)/2
  have Am:Monotone a:=by
    intro i j J
    have Q:(z i:ℝ)≤(z j:ℝ):=by exact_mod_cast Zm J
    dsimp [a]
    linarith
  have A(i:Fin (n+1)):phase L r (r i)=target a i:=by
    rw [Z,target,base_formula]
    unfold a
    ring
  have M:=necessary_offset_margin HL a r Am A
  have Lo(i:Fin (n+1)):0≤z i:=by
    have J:-((L:ℝ)/2)< a i:=(abs_lt.mp (M i)).1
    unfold a at J
    have T:(-1:ℝ)< z i:=by linarith
    have U:(-1:ℤ)< z i:=by exact_mod_cast T
    omega
  have Hi(i:Fin (n+1)):z i < (L:ℤ)-1:=by
    have J:a i< (L:ℝ)/2:=(abs_lt.mp (M i)).2
    unfold a at J
    have T:(z i:ℝ)< (L:ℝ)-1:=by linarith
    exact_mod_cast T
  let k:Fin (n+1)→Fin (L-1):=fun i=>⟨(z i).toNat,by have P:=Hi i;omega⟩
  have Km:Monotone k:=by
    intro i j J
    change (z i).toNat≤(z j).toNat
    have Q:=Zm J
    omega
  have Ka(i:Fin (n+1)):gridOffset k i=a i:=by
    have E:((z i).toNat:ℝ)=(z i:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (Lo i)
    unfold gridOffset k a
    rw [E]
  refine ⟨k,⟨Km,?_⟩,?_⟩
  · intro i
    rw [A i]
    simp only [target,Ka]
  · intro h Hh
    apply grid_target_injective
    intro i
    rw [←Hh.2 i,A i]
    simp only [target,Ka]

theorem every_sorted_real_grid {n L:ℕ}(HL:2≤L)(r:Fin n→ℝ)(R:StrictMono r)
    (H:∀i,rationalBethe L r i):
    ∃!k:Fin n→Fin (L-1),Monotone k ∧ ∀i,phase L r (r i)=target (gridOffset k) i:=by
  cases n with
  | zero=>
    refine ⟨fun i=>Fin.elim0 i,⟨?_,?_⟩,?_⟩
    · intro i;exact Fin.elim0 i
    · intro i;exact Fin.elim0 i
    · intro h _;funext i;exact Fin.elim0 i
  | succ n=>exact every_sorted_real_grid_succ HL r R H
end AdS5CFT4.Perturbative.SL2.General
#print axioms AdS5CFT4.Perturbative.SL2.General.every_sorted_real_grid
