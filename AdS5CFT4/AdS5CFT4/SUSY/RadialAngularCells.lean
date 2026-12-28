import AdS5CFT4.SUSY.RadialAngularProjection
import AdS5CFT4.SUSY.PositiveCrossingSpectralMeasure

/-! Original full angle-dependent ρ expansion of a unitary
ordinary block (Hogervorst--Rychkov 1303.1111 Eq.3.2):
positive coefficients B_{n,j} multiplying the true order-one
normalized Gegenbauer, and at n=0 only the primary spin.
The sum at η=1 is the independently used original radial
coefficient. These representation-theoretic expansion facts
are physical inputs, not proved from orthogonality alone. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Filter Finset PositiveCrossing
open scoped Topology Classical

structure AngularDatum extends Datum where
  B : ℕ→ℕ→ℝ
  B_nonneg : ∀ n j,0≤B n j
  angular_sum : ∀n,HasSum (B n) (radial.coeff n)
  primary_only : ∀ j≠spin,B 0 j=0

def baseData {ι:Type*}(d:ι→AngularDatum):ι→Datum:=fun i=>(d i).toDatum
abbrev AngularCell (ι:Type*):= (ι×ℕ)×ℕ

def angCell {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(p:AngularCell ι):ℝ:=
  weight (d p.1.1).toDatum*(d p.1.1).B p.1.2 p.2*r^(cellEnergy (baseData d) p.1)

lemma angCell_nonneg {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)(p:AngularCell ι):
    0≤angCell d r p:=
  mul_nonneg (mul_nonneg (weight_nonneg _) ((d p.1.1).B_nonneg _ _)) (rpow_nonneg hr _)

lemma actual_angular_row {ι:Type*}(d:ι→AngularDatum)(r:ℝ)(p:ι×ℕ):
    HasSum (fun j:ℕ=>angCell d r (p,j)) (radialCell (baseData d) r p):=by
  convert (((d p.1).angular_sum p.2).mul_left (weight (d p.1).toDatum)).mul_right
    (r^(cellEnergy (baseData d) p)) using 1 <;>rfl

theorem actual_angular_cell_sum {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)
    (R:Summable (radialCell (baseData d) r)):
    Summable (angCell d r) ∧
      (∑'p,angCell d r p)=∑'p,radialCell (baseData d) r p:=by
  have A:Summable (angCell d r):=by
    apply (summable_prod_of_nonneg (fun p=>angCell_nonneg d hr p)).2
    exact ⟨fun p=>(actual_angular_row d r p).summable,
      R.congr (fun p=>(actual_angular_row d r p).tsum_eq.symm)⟩
  refine ⟨A,?_⟩
  rw [A.tsum_prod' (fun p=>(actual_angular_row d r p).summable)]
  simp only [(actual_angular_row d r _).tsum_eq]

def angularLong {ι:Type*}(d:ι→AngularDatum)(r θ:ℝ):ℝ:=
  ∑'p:AngularCell ι,angCell d r p*angular p.2 θ

theorem actual_angular_absolute {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)
    (R:Summable (radialCell (baseData d) r))(θ:ℝ):
    Summable (fun p:AngularCell ι=>‖angCell d r p*angular p.2 θ‖):=by
  apply Summable.of_nonneg_of_le (fun p=>norm_nonneg _) ?_ (actual_angular_cell_sum d hr R).1
  intro p
  rw [norm_mul,Real.norm_of_nonneg (angCell_nonneg d hr p)]
  exact mul_le_of_le_one_right (angCell_nonneg d hr p) (actual_angular_bound _ _)

theorem actual_angular_diagonal {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0≤r)
    (R:Summable (radialCell (baseData d) r)):angularLong d r 0=longRead (baseData d) r:=by
  have Y(j:ℕ):angular j 0=1:=by
    unfold angular
    rw [cos_zero,AdS5CFT4.Protected.GlobalCylinder.gegenOne_diagonal]
    exact div_self (by positivity)
  unfold angularLong longRead
  simp_rw [Y,mul_one]
  exact (actual_angular_cell_sum d hr R).2

/-- One common high-radius majorant controls the full
angle-dependent expansion for all finite central charges
on the stated physical branch. -/
theorem physical_angular_summable {ι:Type*}(d:ι→AngularDatum){c r:ℝ}
    (hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c))
    (hr:0<r)(H:r<highR):Summable (angCell d r)∧
      ∀θ,Summable (fun p:AngularCell ι=>‖angCell d r p*angular p.2 θ‖):=by
  have R:=actual_cells_summable (baseData d) hc cross hr H
  exact ⟨(actual_angular_cell_sum d hr.le R).1,actual_angular_absolute d hr.le R⟩

#print axioms actual_angular_cell_sum
#print axioms actual_angular_diagonal
#print axioms physical_angular_summable
end AdS5CFT4.SUSY.RadialAngular
