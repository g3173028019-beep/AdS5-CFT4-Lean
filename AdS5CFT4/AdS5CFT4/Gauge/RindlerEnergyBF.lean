import AdS5CFT4.Gauge.RindlerEnergyBFLocal
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! True compact-data BF positivity at and above the AdS5 bound.
The completed square is integrated by the four-spatial-dimensional
divergence theorem; the radial work cannot simply be dropped for an
arbitrary UV/logarithmic or horizon boundary condition. The previously
proved coherent-state bridge now admits the selected physical m²L²=-4
20' mass, with the same modular/free-field premises. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.Rindler
open scoped Topology

theorem bf_charge_exact {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(F:World→ℝ)
    (H:∀x∈Icc a b,DifferentiableAt ℝ F (event t x))
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IM:IntegrableOn (fun x=>improvedEnergy L M2 F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b):
    energyCharge L M2 t F a b=∫x in Icc a b,improvedEnergy L M2 F (event t x):=by
  let V:=fun (i:Spatial)(x:Slice)=>bfBoundary L F i (event t x)
  let D:=fun (i:Spatial)(x:Slice)=>fderiv ℝ (V i) x
  have dif (x:Slice)(hx:x∈Icc a b)(i:Spatial):DifferentiableAt ℝ (V i) x:=
    (bf_boundary_diff L F i (H x hx)).comp x (event_diff t x)
  have loc (x:Slice)(hx:x∈Icc a b):(∑i:Spatial,D i x (e i))=
      2*energyAt L M2 F (event t x)-2*improvedEnergy L M2 F (event t x):=by
    have eq (i:Spatial):D i x (e i)=p (bfBoundary L F i) (event t x) i.succ:=
      actual_slice_partial (bf_boundary_diff L F i (H x hx)) i
    simp_rw [eq]
    have T:=actual_BF_ground_transform (M2:=M2) lp (q:=event t x) (rp.trans_le (hx.1 0)) F (H x hx)
    linarith
  have c (i:Spatial):ContinuousOn (V i) (Icc a b):=fun x hx=>(dif x hx i).continuousAt.continuousWithinAt
  have J:IntegrableOn (fun x=>2*energyAt L M2 F (event t x)-2*improvedEnergy L M2 F (event t x)) (Icc a b):=
    (IE.const_mul 2).sub (IM.const_mul 2)
  have integ:IntegrableOn (fun x=>∑i:Spatial,D i x (e i)) (Icc a b):=
    J.congr_fun (fun x hx=>(loc x hx).symm) measurableSet_Icc
  have B:=integral_divergence_of_hasFDerivAt_off_countable' (n:=3) a b box V D ∅ countable_empty c
    (fun x hx i=>(dif x ⟨fun j=>(hx.1 j trivial).1.le,fun j=>(hx.1 j trivial).2.le⟩ i).hasFDerivAt) integ
  change (∫x in Icc a b,∑i:Spatial,D i x (e i))=∑i:Spatial,(
      (∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (b i) x))-
      ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (a i) x)) at B
  have zeroD:(∑i:Spatial,((∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (b i) x))-
      ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (a i) x)))=0:=by
    apply Finset.sum_eq_zero
    intro i _
    have A:(∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (b i) x))=0:=by
      rw [show (∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (b i) x))=
          ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),(0:ℝ) from
          setIntegral_congr_fun measurableSet_Icc (fun x hx=>by simp [V,bfBoundary,(zero i x hx).2])]
      simp
    have B0:(∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (a i) x))=0:=by
      rw [show (∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),V i (i.insertNth (a i) x))=
          ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),(0:ℝ) from
          setIntegral_congr_fun measurableSet_Icc (fun x hx=>by simp [V,bfBoundary,(zero i x hx).1])]
      simp
    rw [A,B0,sub_self]
  rw [zeroD,setIntegral_congr_fun measurableSet_Icc loc,integral_sub (IE.const_mul 2) (IM.const_mul 2),
    integral_const_mul,integral_const_mul] at B
  unfold energyCharge
  linarith

theorem bf_wedge_positive {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(Bf:0≤bfMass L M2)(F:World→ℝ)
    (H:∀x∈Icc a b,DifferentiableAt ℝ F (event t x))
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IM:IntegrableOn (fun x=>improvedEnergy L M2 F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b)(K:compactData t F a b):0≤wedgeEnergy L M2 t F:=by
  rw [←(charges_supported (M2:=M2) rp F K).1,bf_charge_exact lp rp box F H IE IM zero]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact improved_nonnegative (q:=event t x) lp (rp.trans_le (hx.1 0)) Bf F

theorem bf_coherent_relative_energy {L M2 t β Sbulk:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)
    (Bf:0≤bfMass L M2)(F:World→ℝ)
    (H:∀x∈Icc a b,SmoothAt F (event t x))
    (P:∀x∈Icc a b,rawWave L M2 F (event t x)=0)
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IS:IntegrableOn (fun x=>originalSym L F (event t x)) (Icc a b))
    (IM:IntegrableOn (fun x=>improvedEnergy L M2 F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b)(K:compactData t F a b)
    (period:Tendsto (fun χ=>tipCircle L β χ/tipLength L χ) (𝓝[>] 0) (𝓝 (2*Real.pi)))
    (coherent:Sbulk=β/2*wedgeSym L t F):
    Sbulk=2*Real.pi*L*wedgeEnergy L M2 t F ∧ 0≤Sbulk:=by
  have B:β=2*Real.pi*L:=(genuine_period lp β).mp period
  rw [coherent,actual_wedge_pairing lp rp box F H P IE IS zero K,B]
  refine ⟨by ring,?_⟩
  have Q:=bf_wedge_positive lp rp box Bf F (fun x hx=>(H x hx).diff) IE IM zero K
  positivity

theorem twentyprime_bf(L:ℝ):bfMass L (-4/L^2)=0:=by unfold bfMass;ring
theorem twentyprime_compact_positive {L t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(F:World→ℝ)
    (H:∀x∈Icc a b,DifferentiableAt ℝ F (event t x))
    (IE:IntegrableOn (fun x=>energyAt L (-4/L^2) F (event t x)) (Icc a b))
    (IM:IntegrableOn (fun x=>improvedEnergy L (-4/L^2) F (event t x)) (Icc a b))
    (zero:DirichletFaces t F a b)(K:compactData t F a b):0≤wedgeEnergy L (-4/L^2) t F:=
  bf_wedge_positive lp rp box (le_of_eq (twentyprime_bf L).symm) F H IE IM zero K

#print axioms bf_charge_exact
#print axioms bf_coherent_relative_energy
#print axioms twentyprime_compact_positive
end AdS5CFT4.Gauge.Rindler.Energy
