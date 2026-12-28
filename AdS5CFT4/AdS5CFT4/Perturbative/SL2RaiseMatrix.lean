import AdS5CFT4.Perturbative.SL2DescendantIntertwine
/-! Literal matrix contraction of the measured one-loop
operator and the actual collinear raising map between
adjacent finite homogeneous spaces. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix

theorem leftRaise(n:ℕ)(i:Fin (n+2))(j:Fin (n+1)):
    (occupation (n+1)*raise n) i j=
      h (n+1) i.val j.val*((n:ℝ)-j.val+1)+h (n+1) i.val (j.val+1)*((j.val:ℝ)+1):=by
  rw [Matrix.mul_apply]
  unfold occupation raise
  simp_rw [mul_add]
  rw [sum_add_distrib]
  have A:(∑k:Fin (n+2),h (n+1) i.val k.val*(if k.val=j.val then (n:ℝ)-j.val+1 else 0))=
      h (n+1) i.val j.val*((n:ℝ)-j.val+1):=by
    rw [sum_eq_single j.castSucc]
    · simp
    · intro k _ K
      have E:k.val≠j.val:=fun e=>K (Fin.ext e)
      simp [E]
    · simp
  have B:(∑k:Fin (n+2),h (n+1) i.val k.val*(if k.val=j.val+1 then (j.val:ℝ)+1 else 0))=
      h (n+1) i.val (j.val+1)*((j.val:ℝ)+1):=by
    rw [sum_eq_single j.succ]
    · simp
    · intro k _ K
      have E:k.val≠j.val+1:=fun e=>K (Fin.ext e)
      simp [E]
    · simp
  rw [A,B];ring

theorem rightRaise(n:ℕ)(i:Fin (n+2))(j:Fin (n+1)):
    (raise n*occupation n) i j=
      ((n:ℝ)+1-i.val)*h n i.val j.val +(i.val:ℝ)*h n (i.val-1) j.val:=by
  rw [Matrix.mul_apply]
  unfold occupation raise
  simp_rw [add_mul]
  rw [sum_add_distrib]
  have A:(∑k:Fin (n+1),(if i.val=k.val then (n:ℝ)-k.val+1 else 0)*h n k.val j.val)=
    ((n:ℝ)+1-i.val)*h n i.val j.val:=by
    by_cases I:i.val<n+1
    · let k:Fin (n+1):=⟨i.val,I⟩
      rw [sum_eq_single k]
      · simp only [k,Fin.val_mk,ite_true];ring
      · intro l _ L
        have Ne:i.val≠l.val:=fun e=>L (Fin.ext e.symm)
        simp [Ne]
      · simp
    · have E:i.val=n+1:=by omega
      have H(k:Fin (n+1)):i.val≠k.val:=by omega
      have Z(k:Fin (n+1)):n+1≠k.val:=by omega
      simp [E,Z]
  have B:(∑k:Fin (n+1),(if i.val=k.val+1 then (k.val:ℝ)+1 else 0)*h n k.val j.val)=
    (i.val:ℝ)*h n (i.val-1) j.val:=by
    by_cases I:i.val=0
    · simp [I]
    · let k:Fin (n+1):=⟨i.val-1,by omega⟩
      rw [sum_eq_single k]
      · have E:i.val=k.val+1:=by change i.val=i.val-1+1;omega
        rw [if_pos E,show (i.val:ℝ)=(k.val:ℝ)+1 by exact_mod_cast E]
      · intro l _ L
        have Ne:i.val≠l.val+1:=by
          intro e;apply L;apply Fin.ext;change l.val=i.val-1;omega
        simp [Ne]
      · simp
  rw [A,B]

theorem actual_raise_commutes(n:ℕ):occupation (n+1)*raise n=raise n*occupation n:=by
  ext i j
  rw [leftRaise,rightRaise]
  exact raise_entry n i.val j.val (by omega) (by omega)

#print axioms actual_raise_commutes
end AdS5CFT4.Perturbative.SL2
