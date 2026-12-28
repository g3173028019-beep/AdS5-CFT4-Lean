import Mathlib

/-! Actual Cuntz oscillator occupancy amplitudes for the
finite internal chain of an open word between two giant
collective coordinates (Berenstein–Dzienkowski 1305.2394).
Each of k slots contains any number of Z insertions; the
site shift thus has no harmonic-oscillator sqrt(n) factor.
The collective boundary Hamiltonian at leading planar one
loop is a separate physical input, not a finite-N trace identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Matrix Finset
abbrev Config(k:ℕ):=Fin k→ℕ
abbrev State(k:ℕ):=Config k→ℂ

def up {k:ℕ}(i:Fin k)(n:Config k):Config k:=Function.update n i (n i+1)
def down {k:ℕ}(i:Fin k)(n:Config k):Config k:=Function.update n i (n i-1)
def ann {k:ℕ}(i:Fin k)(ψ:State k)(n:Config k):ℂ:=ψ (up i n)
def cre {k:ℕ}(i:Fin k)(ψ:State k)(n:Config k):ℂ:=
  if n i=0 then 0 else ψ (down i n)
def vacuumProjection {k:ℕ}(i:Fin k)(ψ:State k)(n:Config k):ℂ:=
  if n i=0 then ψ n else 0

theorem up_injective {k:ℕ}(i:Fin k):Function.Injective (up i):=by
  intro n m H
  funext j
  have E:=congrFun H j
  by_cases J:j=i
  · subst j; simp [up] at E; exact E
  · simpa [up,Function.update_of_ne J] using E

theorem down_up {k:ℕ}(i:Fin k)(n:Config k):down i (up i n)=n:=by
  funext j
  by_cases H:j=i
  · subst j;simp [down,up]
  · simp [down,up,Function.update_of_ne H]

theorem up_down {k:ℕ}(i:Fin k)(n:Config k)(H:n i≠0):up i (down i n)=n:=by
  funext j
  by_cases E:j=i
  · subst j;simp [down,up,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr H)]
  · simp [down,up,Function.update_of_ne E]

theorem actual_Cuntz {k:ℕ}(i:Fin k)(ψ:State k):
    ann i (cre i ψ)=ψ ∧ cre i (ann i ψ)=ψ-vacuumProjection i ψ:=by
  constructor
  · funext n
    unfold ann cre
    rw [if_neg (show up i n i≠0 by simp [up]),down_up]
  · funext n
    unfold cre ann vacuumProjection
    by_cases H:n i=0
    · simp [H]
    · simp [H,up_down i n H]

theorem ann_square_summable {k:ℕ}(i:Fin k)(ψ:State k)
    (H:Summable (fun n=>‖ψ n‖^2)):
    Summable (fun n=>‖ann i ψ n‖^2):=
  H.comp_injective (up_injective i)

def amplitude(z:ℂ)(n:ℕ):ℂ:=(Real.sqrt (1-‖z‖^2):ℂ)*z^n
def coherent {k:ℕ}(z:Fin k→ℂ)(n:Config k):ℂ:=∏i:Fin k,amplitude (z i) (n i)

theorem site_recur(z:ℂ)(n:ℕ):amplitude z (n+1)=z*amplitude z n:=by
  unfold amplitude;rw [pow_succ];ring

theorem actual_coherent_shift {k:ℕ}(i:Fin k)(z:Fin k→ℂ)(n:Config k):
    ann i (coherent z) n=z i*coherent z n:=by
  unfold ann coherent up
  have E:(fun j:Fin k=>amplitude (z j) (Function.update n i (n i+1) j))=
      Function.update (fun j=>amplitude (z j) (n j)) i (amplitude (z i) (n i+1)):=by
    funext j
    by_cases H:j=i
    · subst j;simp
    · simp [Function.update_of_ne H]
  rw [E,Finset.prod_update_of_mem (Finset.mem_univ i),site_recur,mul_assoc]
  rw [Finset.sdiff_singleton_eq_erase]
  congr 1
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)

theorem site_square(z:ℂ)(H:‖z‖<1)(n:ℕ):
    ‖amplitude z n‖^2=(1-‖z‖^2)*(‖z‖^2)^n:=by
  have N:0≤1-‖z‖^2:=by nlinarith [norm_nonneg z]
  unfold amplitude
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_pow,mul_pow,Real.sq_sqrt N]
  rw [←pow_mul,←pow_mul, Nat.mul_comm n 2,mul_comm]

theorem normalized_site(z:ℂ)(H:‖z‖<1):HasSum (fun n:ℕ=>‖amplitude z n‖^2) 1:=by
  have R:‖z‖^2<1:=by nlinarith [norm_nonneg z]
  simp_rw [site_square z H]
  convert (hasSum_geometric_of_lt_one (by positivity:0≤‖z‖^2) R).mul_left (1-‖z‖^2) using 1
  field_simp [show 1-‖z‖^2≠0 by linarith]

theorem coherent_square {k:ℕ}(z:Fin k→ℂ)(n:Config k):
    ‖coherent z n‖^2=∏i:Fin k,‖amplitude (z i) (n i)‖^2:=by
  unfold coherent; rw [norm_prod,Finset.prod_pow]

theorem normalized_coherent(k:ℕ)(z:Fin k→ℂ)(H:∀i,‖z i‖<1):
    HasSum (fun n:Config k=>‖coherent z n‖^2) 1:=by
  induction k with
  | zero=>
    have I:Unique (Config 0):=inferInstance
    simpa [coherent] using (hasSum_fintype (f:=fun n:Config 0=>1))
  | succ k ih=>
    have A:=normalized_site (z 0) (H 0)
    have B:=ih (fun i=>z i.succ) (fun i=>H i.succ)
    let f:ℕ→ℝ:=fun n=>‖amplitude (z 0) n‖^2
    let g:Config k→ℝ:=fun n=>‖coherent (fun i=>z i.succ) n‖^2
    have F:Summable (fun n=>‖f n‖):=by simpa [f,Real.norm_eq_abs,sq_abs] using A.summable
    have G:Summable (fun n=>‖g n‖):=by simpa [g,Real.norm_eq_abs,sq_abs] using B.summable
    have C:=summable_mul_of_summable_norm F G
    have T: (∑'n:ℕ×Config k,f n.1*g n.2)=1:=by
      rw [←tsum_mul_tsum_of_summable_norm F G]
      change (∑'n:ℕ,‖amplitude (z 0) n‖^2)*(∑'n:Config k,‖coherent (fun i=>z i.succ) n‖^2)=1
      rw [A.tsum_eq,B.tsum_eq,one_mul]
    let e:=Fin.consEquiv (fun _:Fin (k+1)=>ℕ)
    have E: (fun n:ℕ×Config k=>‖coherent z (e n)‖^2)=fun n=>f n.1*g n.2:=by
      funext n
      obtain ⟨a,b⟩:=n
      rw [coherent_square,Fin.prod_univ_succ]
      change ‖amplitude (z 0) a‖^2*(∏i:Fin k,‖amplitude (z i.succ) (b i)‖^2)=_
      rw [←coherent_square]
    apply e.hasSum_iff.mp
    change HasSum (fun n=>‖coherent z (e n)‖^2) 1
    rw [E,←T]
    exact C.hasSum

#print axioms actual_Cuntz
#print axioms actual_coherent_shift
#print axioms normalized_coherent
end AdS5CFT4.Perturbative.GiantCuntz
