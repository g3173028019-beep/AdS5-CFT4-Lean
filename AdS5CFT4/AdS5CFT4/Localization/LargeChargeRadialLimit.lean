import AdS5CFT4.Localization.LargeChargeRadialEntry
/-! # Fixed-rank high-charge limit from genuine radial moments
For growing radial excitation n and fixed integer offsets, the
three scaled entries converge to 1,2,1. A finite-degree matrix
element is then the actual limit of this three-step walk, not
a guessed random-matrix saddle or limit where N also grows.
-/
noncomputable section
open Real Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel MassLocal
def walk:ℕ→ℤ→ℝ
  | 0,d=>if d=0 then 1 else 0
  | p+1,d=>walk p (d-1)+2*walk p d+walk p (d+1)
def r(D n:ℕ):ℝ:=((n:ℝ)+D)⁻¹
lemma r_pos(D n:ℕ)(D0:0<D):0<r D n:=by unfold r;positivity
lemma r_limit(D:ℕ):Tendsto (r D) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
lemma stay_limit(a:ℝ)(D i:ℕ)(D0:0<D):
    Tendsto (fun n:ℕ↦stay a (r D n) (n+i)) atTop (𝓝 2):=by
  have H:=((r_limit D).const_mul (a+2*i-2*D)).const_add 2
  simp only [mul_zero,add_zero] at H
  apply H.congr
  intro n
  unfold stay r
  have E:(n:ℝ)+D≠0:=by positivity
  push_cast
  field_simp [E]
  ring
lemma down_limit(a:ℝ)(D i:ℕ)(D0:0<D):
    Tendsto (fun n:ℕ↦down a (r D n) (n+i)) atTop (𝓝 1):=by
  have H:=(((r_limit D).const_mul ((i:ℝ)-D)).const_add 1).mul
    (((r_limit D).const_mul (a+i-1-D)).const_add 1)
  simp only [mul_zero,add_zero,one_mul] at H
  apply H.congr
  intro n
  unfold down r
  have E:(n:ℝ)+D≠0:=by positivity
  push_cast
  field_simp [E]
  ring
theorem actual_limit{N:ℕ}(N2:1<N)(D p i j:ℕ)(D0:0<D)(HI : p ≤ i):
    Tendsto (fun n:ℕ↦entry N2 (r D n) p (n+i) (n+j)) atTop
      (𝓝 (walk p ((j:ℤ)-i))):=by
  induction p generalizing i j with
  | zero=>
    have E(n:ℕ):entry N2 (r D n) 0 (n+i) (n+j)=walk 0 ((j:ℤ)-i):=by
      rw [entry_zero N2 (r_pos D n D0),walk]
      by_cases D:i=j
      · subst j;simp
      · rw [if_neg (by omega),if_neg (by omega)]
    simp_rw [E]
    exact tendsto_const_nhds
  | succ p ih=>
    have A:=ih (i+1) j (by omega)
    have B:=ih i j (by omega)
    have C:=ih (i-1) j (by omega)
    have E:(j:ℤ)-(↑(i+1):ℤ)=(j:ℤ)-i-1:=by push_cast;ring
    have F:(j:ℤ)-(↑(i-1):ℤ)=(j:ℤ)-i+1:=by omega
    rw [E] at A
    rw [F] at C
    have H:=(A.add ((stay_limit (shape N) D i D0).mul B)).add
      ((down_limit (shape N) D i D0).mul C)
    simp only [one_mul] at H
    rw [walk]
    apply H.congr
    intro n
    have T:=entry_step N2 (r D n) p (n+(i-1)) (n+j)
    rw [show n+(i-1)+1=n+i by omega,show n+(i-1)+2=n+(i+1) by omega] at T
    exact T.symm
/-- All fixed moments of the actual normalized heavy radial state,
at fixed gauge rank, have a finite-walk limit. -/
theorem radial_moment_limit{N:ℕ}(N2:1<N)(p:ℕ):
    Tendsto (fun j:ℕ↦Rread N2 ((C ((j:ℝ)⁻¹)*X)^p*(Lp N j)^2)/
      h (shape N) j) atTop (𝓝 (walk p 0)):=by
  apply (tendsto_add_atTop_iff_nat (p+1)).mp
  have H:=actual_limit N2 (p+1) p (p+1) (p+1) (by omega) (by omega)
  simp only [sub_self] at H
  apply H.congr
  intro n
  have J:=measured_diagonal N2 (r_pos (p+1) n (by omega)) p (n+(p+1))
  simpa [r,Nat.cast_add] using J
#print axioms actual_limit
#print axioms radial_moment_limit
end AdS5CFT4.Localization.LargeChargeRadial
