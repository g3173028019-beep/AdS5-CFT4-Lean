import AdS5CFT4.Gauge.RindlerEnergySlice
/-! The selected free real scalar coherent-state wedge bridge.
External physics: the modular group of the AdS wedge vacuum is the
geometric boost (Bros--Epstein--Moschella hep-th/0111255; wedge modular
construction in Neeb arXiv:2107.13288), and the free Weyl coherent-state
Araki relative entropy is half the symplectic pairing with the modular
generator (cf. arXiv:1901.02366 and arXiv:2105.04303). These are stated
premises for the selected state, not proved by the classical integral.
JLMS arXiv:1512.06431, when assumed separately at leading gravitational
order, relates this bulk relative entropy to its boundary value.
No general interacting modular algebra or full quantum-gravity statement. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open Set Filter MeasureTheory AdS5CFT4.Gauge.Rindler
open scoped Topology

def wholeWedge(L:ℝ):Set Slice:={x|L<x 0}
def wedgeEnergy(L M2 t:ℝ)(F:World→ℝ):ℝ:=∫x in wholeWedge L,energyAt L M2 F (event t x)
def wedgeSym(L t:ℝ)(F:World→ℝ):ℝ:=∫x in wholeWedge L,originalSym L F (event t x)

def compactData(t:ℝ)(F:World→ℝ)(a b:Slice):Prop:=
  ∀x∉Icc a b,F (event t x)=0 ∧ ∀i:Idx,p F (event t x) i=0

theorem measurable_wedge(L:ℝ):MeasurableSet (wholeWedge L):=by
  change MeasurableSet ((fun x:Slice=>x 0) ⁻¹' Ioi L)
  exact (continuous_apply (0:Spatial)).measurable measurableSet_Ioi
theorem box_in_wedge {L:ℝ}{a b:Slice}(rp:L<a 0):Icc a b⊆wholeWedge L:=by
  intro x hx
  exact rp.trans_le (hx.1 0)

theorem charges_supported {L M2 t:ℝ}{a b:Slice}(rp:L<a 0)(F:World→ℝ)
    (K:compactData t F a b):energyCharge L M2 t F a b=wedgeEnergy L M2 t F ∧
      symCharge L t F a b=wedgeSym L t F:=by
  unfold energyCharge wedgeEnergy symCharge wedgeSym
  constructor
  · symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_wedge L) (box_in_wedge rp)
    intro x hx
    obtain ⟨F0,D0⟩:=K x hx.2
    simp [energyAt,energy,F0,D0]
  · symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_wedge L) (box_in_wedge rp)
    intro x hx
    obtain ⟨F0,D0⟩:=K x hx.2
    simp [originalSym,F0,d,D0]

theorem actual_wedge_pairing {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(F:World→ℝ)
    (H:∀x∈Icc a b,SmoothAt F (event t x))
    (P:∀x∈Icc a b,rawWave L M2 F (event t x)=0)
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IS:IntegrableOn (fun x=>originalSym L F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b)(K:compactData t F a b):
    wedgeSym L t F=2*wedgeEnergy L M2 t F:=by
  have W:=symplectic_twice_charge lp rp box F H P IE IS zero
  obtain ⟨A,B⟩:=charges_supported (M2:=M2) rp F K
  rw [A,B] at W;exact W

theorem wedge_positive {L M2 t:ℝ}(lp:0<L)(mp:0≤M2)(F:World→ℝ):
    0≤wedgeEnergy L M2 t F:=by
  apply setIntegral_nonneg (measurable_wedge L)
  intro x hx
  exact classical_energy_nonneg lp hx mp _ _

theorem wedge_is_stress_charge {L M2 t:ℝ}(lp:0<L)(F:World→ℝ):
    wedgeEnergy L M2 t F=
      ∫x in wholeWedge L,Real.sqrt (inducedSlice L (event t x)).det*
        (∑i:Idx,unitNormal L (event t x) i*originalStress L M2 (event t x)
          (F (event t x)) (p F (event t x)) i 0):=by
  apply setIntegral_congr_fun (measurable_wedge L)
  intro x hx
  exact (physical_killing_charge lp (q:=event t x) hx M2 _ _).symm

theorem coherent_relative_energy {L M2 t β Sbulk:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(mp:0≤M2)(F:World→ℝ)
    (H:∀x∈Icc a b,SmoothAt F (event t x))
    (P:∀x∈Icc a b,rawWave L M2 F (event t x)=0)
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IS:IntegrableOn (fun x=>originalSym L F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b)(K:compactData t F a b)
    (period:Tendsto (fun χ=>tipCircle L β χ/tipLength L χ) (𝓝[>] 0) (𝓝 (2*Real.pi)))
    (coherent:Sbulk=β/2*wedgeSym L t F):
    Sbulk=2*Real.pi*L*wedgeEnergy L M2 t F ∧ 0≤Sbulk:=by
  have B:β=2*Real.pi*L:=(genuine_period lp β).mp period
  rw [coherent,actual_wedge_pairing lp rp box F H P IE IS zero K,B]
  refine ⟨by ring,?_⟩
  have Q:=wedge_positive (M2:=M2) (t:=t) lp mp F
  positivity
#print axioms actual_wedge_pairing
#print axioms wedge_is_stress_charge
#print axioms coherent_relative_energy
end AdS5CFT4.Gauge.Rindler.Energy
