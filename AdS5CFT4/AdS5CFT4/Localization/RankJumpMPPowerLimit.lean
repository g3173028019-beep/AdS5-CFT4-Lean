import AdS5CFT4.Localization.RankJumpMPPowerEntry
/-! Local constant-coefficient limit of the true normalized MP
orbital of growing degree. This is the undamped, fixed flux model:
the source Gaussian regulator has already been removed first. -/
noncomputable section
open Real Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP

def walk:ℕ → ℤ → ℝ
  | 0,d=>if d=0 then 1 else 0
  | p+1,d=>walk p (d-1)+walk p (d+1)
def r(D n:ℕ):ℝ:=2*((n:ℝ)+D)⁻¹

lemma r_pos(D n:ℕ)(D0:0 < D):0 < r D n:=by unfold r;positivity

lemma inv_limit(D:ℕ):Tendsto (fun n:ℕ=>((n:ℝ)+D)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma down_limit(d D i:ℕ)(D0:0 < D):
    Tendsto (fun n:ℕ=>down d (r D n) (n+i)) atTop (𝓝 1):=by
  have H:=(((inv_limit D).const_mul ((i:ℝ)-D)).const_add 1).mul
    (((inv_limit D).const_mul ((d:ℝ)+i-1-D)).const_add 1)
  simp only [mul_zero,add_zero,one_mul] at H
  apply H.congr
  intro n
  unfold down r beta
  have E:(n:ℝ)+D ≠ 0:=by positivity
  push_cast
  field_simp [E] <;> ring

theorem actual_limit(odd:Bool)(m D p i j:ℕ)(D0:0 < D)(HI:p ≤ i):
    Tendsto (fun n:ℕ=>entry odd m (r D n) p (n+i) (n+j)) atTop
      (𝓝 (walk p ((j:ℤ)-i))):=by
  induction p generalizing i j with
  | zero=>
    have E(n:ℕ):entry odd m (r D n) 0 (n+i) (n+j)=walk 0 ((j:ℤ)-i):=by
      rw [entry_zero odd m (r_pos D n D0),walk]
      by_cases J:i=j
      · subst j;simp
      · rw [if_neg (by omega),if_neg (by omega)]
    simp_rw [E]
    exact tendsto_const_nhds
  | succ p ih=>
    have A:=ih (i+1) j (by omega)
    have C:=ih (i-1) j (by omega)
    have E:(j:ℤ)-(↑(i+1):ℤ)=(j:ℤ)-i-1:=by push_cast;ring
    have F:(j:ℤ)-(↑(i-1):ℤ)=(j:ℤ)-i+1:=by omega
    rw [E] at A
    rw [F] at C
    have H:=A.add ((down_limit (exponent odd m) D i D0).mul C)
    simp only [one_mul] at H
    rw [walk]
    apply H.congr
    intro n
    have T:=entry_step odd m (r D n) p (n+(i-1)) (n+j)
    rw [show n+(i-1)+1=n+i by omega,show n+(i-1)+2=n+(i+1) by omega] at T
    exact T.symm

theorem orbital_scaled_limit(odd:Bool)(m p:ℕ):
    Tendsto (fun j:ℕ=> (2*(j:ℝ)⁻¹)^p*orbitalPower odd m j p) atTop
      (𝓝 (walk p 0)):=by
  apply (tendsto_add_atTop_iff_nat (p+1)).mp
  have H:=actual_limit odd m (p+1) p (p+1) (p+1) (by omega) (by omega)
  simp only [sub_self] at H
  apply H.congr
  intro n
  have J:=measured_diagonal odd m (r_pos (p+1) n (by omega)) p (n+(p+1))
  simpa [r,Nat.cast_add] using J

#print axioms actual_limit
#print axioms orbital_scaled_limit
end AdS5CFT4.Localization.RankJumpMP
