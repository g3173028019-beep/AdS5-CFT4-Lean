import AdS5CFT4.Protected.CartanKKCharacters
import AdS5CFT4.Protected.CartanCSVariation
/-! # The finite-N Cartan R anomaly from the KK level defect and doubleton ghost
Spectrum input: Bilal–Chu hep-th/9907106, table (17), from the KK operator
spectrum of IIB on the round S⁵. Formula (18) is also a physical input:
a regulated left 5d Dirac determinant contributes minus half the cubic index.
The right mirror and the symplectic-Majorana half weight are kept separately.
This proves the regulated character cancellation *at every KK level before*
summing an infinite series. It does not independently derive the IIB fermion
spectrum, parity-anomaly determinant/APS theorem, or high string-state behavior. -/
noncomputable section
namespace AdS5CFT4.Protected.Cartan.KK
open BigOperators
inductive Field where | gravitino | lambda | lambdaPrime | lambdaBis deriving DecidableEq, Fintype
inductive Branch where | low | high deriving DecidableEq, Fintype
structure Fermion where
  a:ℕ
  b:ℕ
  c:ℕ
  mL:ℚ
/-- (Left multiplet) masses and SU(4) Dynkin labels of all four spinor pairs.
The three paired towers are insensitive to interchanging the names of a
complex irrep and its conjugate. The λ lower branch genuinely excludes k=0. -/
def raw (k:ℕ):Field→Branch→Option Fermion
  | .gravitino, .low=>some ⟨1,k,0,k+3/2⟩
  | .gravitino, .high=>some ⟨0,k,1,-((k:ℚ)+7/2)⟩
  | .lambda, .low=>if k=0 then none else some ⟨0,k,1,-((k:ℚ)-1/2)⟩
  | .lambda, .high=>some ⟨1,k,0,k+11/2⟩
  | .lambdaPrime, .low=>some ⟨0,k,1,-((k:ℚ)+3/2)⟩
  | .lambdaPrime, .high=>some ⟨1,k,0,k+7/2⟩
  | .lambdaBis, .low=>some ⟨2,k,1,-((k:ℚ)+9/2)⟩
  | .lambdaBis, .high=>some ⟨1,k,2,k+5/2⟩
def anomalyIndex (a b c:ℕ):ℝ:=2*cubic (a+b+c) a b c (sourceAxis 0) (sourceAxis 1) (sourceAxis 2)
theorem anti (a b c:ℕ):anomalyIndex c b a= -anomalyIndex a b c:=by
  unfold anomalyIndex
  rw [show c+b+a=a+b+c by omega,conjugate_cubic rfl];ring
theorem fundamental:anomalyIndex 1 0 0=1:=by
  change 2*cubic 1 1 0 0 _ _ _=1;rw [actual_fund];norm_num [mixed,sourceAxis,Pi.single_apply]
def induced (ψ:Fermion) (right:Bool):ℝ:=
  (if right then (1/2:ℝ) else -1/2)*anomalyIndex
    (if right then ψ.c else ψ.a) ψ.b (if right then ψ.a else ψ.c)
def physical (ψ:Option Fermion):ℝ:=match ψ with
  | none=>0
  | some φ=>(induced φ false+induced φ true)/2
lemma mirror_majorana (ψ:Fermion):physical (some ψ)= -(anomalyIndex ψ.a ψ.b ψ.c)/2:=by
  simp only [physical,induced,ite_true,ite_false,Bool.false_eq_true];rw [anti ψ.a ψ.b ψ.c];ring
def pair (k:ℕ) (F:Field):ℝ:=physical (raw k F .low)+physical (raw k F .high)
theorem other_families (k:ℕ):
    pair k .gravitino=0 ∧ pair k .lambdaPrime=0 ∧ pair k .lambdaBis=0:=by
  unfold pair;dsimp only [raw];simp only [mirror_majorana]
  rw [anti 1 k 0,anti 2 k 1];refine ⟨?_,?_,?_⟩ <;> ring
theorem lambda_tail (k:ℕ):pair (k+1) .lambda=0:=by
  unfold pair;simp only [raw,Nat.succ_ne_zero,if_false,mirror_majorana];rw [anti 1 (k+1) 0];ring
theorem missing:pair 0 .lambda= -1/2:=by
  rw [pair];simp only [raw,if_true,physical];change 0+physical (some ⟨1,0,0,11/2⟩)=_
  rw [mirror_majorana,fundamental];ring
def level (k:ℕ):ℝ:=pair k .gravitino+pair k .lambda+pair k .lambdaPrime+pair k .lambdaBis
theorem all_levels (k:ℕ):level k=if k=0 then -1/2 else 0:=by
  obtain ⟨G,P,B⟩:=other_families k;rw [level,G,P,B];simp only [zero_add,add_zero]
  cases k with
  | zero=>simpa using missing
  | succ n=>simpa using lambda_tail n
/-- Any common cutoff at a whole level leaves precisely the same residual
as soon as level zero is included. This is not summation by ascending |m|. -/
theorem every_cutoff (n:ℕ):∑ k∈Finset.range (n+1),level k= -1/2:=by simp [all_levels]
theorem grouped_sum:HasSum level (-1/2):=by
  rw [show level=(fun k=>if k=0 then (-1/2:ℝ) else 0) from funext all_levels]
  exact hasSum_ite_eq 0 (-1/2)
/-- The commuting Faddeev–Popov spinor is in the missing conjugate 4;
inverse determinant reverses the determinant sign. Its −1/2 is not a
chosen value for an arbitrary regulator. Bosonic spin-1 real families
[a,k,a] have exactly vanishing cubic character at every level. -/
def doubletonGhost:ℝ:=(1/2:ℝ)*anomalyIndex 0 0 1
lemma ghost_value:doubletonGhost= -1/2:=by rw [doubletonGhost,anti 1 0 0,fundamental];ring
theorem real_bosons (a k:ℕ):anomalyIndex a k a=0:=by unfold anomalyIndex;rw [real_zero rfl,mul_zero]
theorem one_loop:(∑' k,level k)+doubletonGhost= -1:=by rw [grouped_sum.tsum_eq,ghost_value];norm_num
/-- This is the KK+ghost one-loop amplitude in the stated regulator, not a claim
that no additional string, boundary-counterterm, or higher-loop effect is possible. -/
theorem finite_N_accounted {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ) (hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    inflow L G+((∑' k,level k)+doubletonGhost)*weylUnit=
      boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N):=by
  rw [one_loop,neg_one_mul];linarith [planar_vs_finite hg ha hl ht hG hr N hN flux iib red]
end AdS5CFT4.Protected.Cartan.KK
#print axioms AdS5CFT4.Protected.Cartan.KK.every_cutoff
#print axioms AdS5CFT4.Protected.Cartan.KK.finite_N_accounted
