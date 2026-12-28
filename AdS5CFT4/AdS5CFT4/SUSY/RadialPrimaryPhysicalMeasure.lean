import AdS5CFT4.SUSY.RadialPrimaryDescendantSum
import AdS5CFT4.SUSY.RadialAngularInverse

/-! Original primary key = (Δ+4, spin). Primary measure is the
aggregate true a₀-weighted OPE-square coefficient at the
reference radius. Universality of the *normalized full
standard conformal block* descendants is an explicit source
input: for fixed external dimensions, equal primary key
has the same relative B_{n,j}/a₀. The actual physical cell
identity, positive regrouping and triangular inverse are
then proved, not merely asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialPrimary
open Real Filter Set PositiveCrossing RadialAngular RadialSpectralInverse
open scoped Topology Classical

def primaryKey {ι:Type*}(d:ι→AngularDatum)(i:ι):PrimaryKey:=
  ((baseData d i).dim+4,(baseData d i).spin)

def primaryCell {ι:Type*}(d:ι→AngularDatum)(i:ι):ℝ:=
  radialCell (baseData d) highR (i,0)

def primaryMeasure {ι:Type*}(d:ι→AngularDatum)(p:PrimaryKey):ℝ:=
  keyWeight (primaryKey d) (primaryCell d) p

def StandardBlockRead {ι:Type*}(d:ι→AngularDatum)(D:DescCoefficients):Prop:=
  ∀ i n j,(d i).B n j=(d i).radial.coeff 0*D (primaryKey d i) n j

theorem actual_primary_cell_source {ι:Type*}(d:ι→AngularDatum)
    (D:DescCoefficients)(W:StandardBlockRead d D)(j:ℕ):
    spinCell d highR j=cellFromPrimary (primaryKey d) (primaryCell d) highR D j:=by
  funext p
  unfold spinCell angCell cellFromPrimary primaryCell radialCell cellEnergy
  rw [W p.1 p.2 j]
  simp only [Nat.cast_zero,add_zero,rpow_add high_pos,rpow_natCast]
  simp only [baseData]
  ring

lemma primaryMeasure_nonneg {ι:Type*}(d:ι→AngularDatum)(p:PrimaryKey):0≤primaryMeasure d p:=
  tsum_nonneg fun i=>cell_nonneg (baseData d) high_pos.le (i.1,0)

theorem primaryMeasure_summable {ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c)):
    Summable (primaryMeasure d):=by
  have A:Summable (primaryCell d):=by
    have R:Summable (fun p:ℕ×ι=>radialCell (baseData d) highR (p.2,p.1)):=
      (actual_reference_cells (baseData d) hc cross).1.prod_symm
    exact ((summable_prod_of_nonneg (f:=fun p:ℕ×ι=>radialCell (baseData d) highR (p.2,p.1))
      (fun p=>cell_nonneg (baseData d) high_pos.le (p.2,p.1))).mp R).1 0
  exact (key_group_sum (primaryKey d) _ A (fun i=>cell_nonneg (baseData d) high_pos.le (i,0))).1

lemma primary_nonzero_visible {ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (p:PrimaryKey)(N:primaryMeasure d p≠0):aggregateWeight (baseData d) p.1≠0:=by
  have A:∃ i:KeyFiber (primaryKey d) p,0<primaryCell d i.1:=by
    by_contra! N0
    have Z(i:KeyFiber (primaryKey d) p):primaryCell d i.1=0:=
      le_antisymm (N0 i) (cell_nonneg (baseData d) high_pos.le (i.1,0))
    unfold primaryMeasure keyWeight at N
    exact N (by simp [Z])
  obtain ⟨i,A⟩:=A
  have E:cellEnergy (baseData d) (i.1,0)=p.1:=by
    have Q:=congrArg Prod.fst i.2
    unfold primaryKey at Q
    simpa [cellEnergy] using Q
  have B:=actual_positive_aggregate_of_cell (baseData d) hc cross (i.1,0) A
  rw [E] at B
  exact B.ne'

theorem actual_spin_primary_read {ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (D:DescCoefficients)(W:StandardBlockRead d D)(e:ℝ)(j:ℕ):
    Summable (fun n:ℕ=>descRow highR D (primaryMeasure d) e j n) ∧
      spinMeasure d j e=spinTotal highR D (primaryMeasure d) e j:=by
  have R:=spinCell_summable d high_pos.le (actual_reference_cells (baseData d) hc cross).1 j
  have V:=actual_primary_cell_source d D W j
  have N(p:ι×ℕ):0≤cellFromPrimary (primaryKey d) (primaryCell d) highR D j p:=by
    rw [←V];exact angCell_nonneg d high_pos.le (p,j)
  have S:Summable (cellFromPrimary (primaryKey d) (primaryCell d) highR D j):=by rwa [←V]
  have A:=actual_descendant_group (primaryKey d) (primaryCell d) highR D e j S N
  rw [←V] at A
  exact A

theorem actual_primary_OPE_inverse {ι κ:Type*}[Countable ι][Countable κ]
    (d:ι→AngularDatum)(d':κ→AngularDatum){c c':ℝ}(hc:3/4<c)(hc':3/4<c')
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (cross':HasSum (fun i=>weight (baseData d' i)*kernel (baseData d' i).gLow (baseData d' i).gHigh) (S2 c'))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight (baseData d) e≠0}.Finite)
    (finite':∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight (baseData d') e≠0}.Finite)
    (D:DescCoefficients)(H:headUnit D)(W:StandardBlockRead d D)(W':StandardBlockRead d' D)
    (eq:∀ᶠ t in atTop,∀θ∈Icc (0:ℝ) π,
      angularLong d (radialTime t) θ=angularLong d' (radialTime t) θ):
    primaryMeasure d=primaryMeasure d':=by
  apply actual_triangular_inverse highR D H
  · intro b
    apply ((finite b).union (finite' b)).subset
    intro e he
    obtain ⟨j,J⟩:=he.2
    by_cases Q:primaryMeasure d (e,j)=0
    · exact Or.inr ⟨he.1,primary_nonzero_visible d' hc' cross' _ (fun E=>J (Q.trans E.symm))⟩
    · exact Or.inl ⟨he.1,primary_nonzero_visible d hc cross _ Q⟩
  · exact fun e j=>(actual_spin_primary_read d hc cross D W e j).1
  · exact fun e j=>(actual_spin_primary_read d' hc' cross' D W' e j).1
  · intro e j
    rw [←(actual_spin_primary_read d hc cross D W e j).2,
      ←(actual_spin_primary_read d' hc' cross' D W' e j).2]
    exact congrFun (actual_angular_inverse d d' hc hc' cross cross' finite finite' eq j) e

#print axioms actual_spin_primary_read
#print axioms actual_primary_OPE_inverse
end AdS5CFT4.SUSY.RadialPrimary
