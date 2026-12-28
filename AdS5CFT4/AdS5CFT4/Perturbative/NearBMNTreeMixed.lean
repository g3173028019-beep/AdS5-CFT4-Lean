import AdS5CFT4.Perturbative.NearBMNTreeForward
/-! # Mixed SO(4)×SO(4) channels from actual polarization packets.
The two mixed transmission/reflection orderings and pair conversion
are not independently assumed amplitudes: label each true external
polarization by its flavor block then extract the same quartic action.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
def masked {d : ℕ} (m : Fin 4→Bool) (v : Fin 4→Fin d→ℂ) :
    Fin 4→Fin d→ℂ := fun i j=>if m i then v i j else 0
def select (m : Fin 4→Bool) (G : BForm) : BForm :=
  fun i j=>if m i && m j then G i j else 0

theorem actual_mask_gram {d : ℕ} (m : Fin 4→Bool) (v : Fin 4→Fin d→ℂ) :
    gram (masked m v)=select m (gram v) := by
  funext i j
  unfold gram masked select
  cases A:m i <;>cases B:m j <;>simp [A,B]

theorem mask_symm (m : Fin 4→Bool) (G : BForm) (H : ∀i j,G i j=G j i) (i j : Fin 4) :
    select m G i j=select m G j i := by
  unfold select
  rw [Bool.and_comm,H i j]

def otherMask (m : Fin 4→Bool) : Fin 4→Bool := fun i=> !(m i)
def transmit : Fin 4→Bool := ![true,false,true,false]
def reflected : Fin 4→Bool := ![true,false,false,true]
def convertPair : Fin 4→Bool := ![true,true,false,false]

def mixedAction (m : Fin 4→Bool) (G : BForm) (a e f p q : ℂ) : Poly :=
  sourceAction a (select (otherMask m) G) (select m G) (legs e f) (legs p q)

theorem total_mask_symm (m : Fin 4→Bool) (G : BForm) (H : ∀i j,G i j=G j i)
    (i j : Fin 4) : total (select (otherMask m) G) (select m G) i j=
      total (select (otherMask m) G) (select m G) j i := by
  unfold total
  rw [mask_symm (otherMask m) G H i j,mask_symm m G H i j]

theorem mixed_transmission (a e f p q : ℂ) (G : BForm) (H : ∀i j,G i j=G j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (mixedAction transmit G a e f p q)=
    (2*(p^2-q^2)+2*(1-2*a)*(flux e f p q)^2)*G 0 2*G 1 3 := by
  unfold mixedAction
  rw [actual_action_split,readout_add,independent_channels,
    gauge_forward a e f p q _ (total_mask_symm transmit G H) E F]
  unfold independentCh PP EE channel weighted total select otherMask transmit legs
  simp
  simp only [H 1 0,H 2 0,H 3 0,H 2 1,H 3 1,H 3 2]
  linear_combination G 0 2*G 1 3*(E-F)

theorem mixed_reflection_zero (a e f p q : ℂ) (G : BForm) (H : ∀i j,G i j=G j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (mixedAction reflected G a e f p q)=0 := by
  unfold mixedAction
  rw [actual_action_split,readout_add,independent_channels,
    gauge_forward a e f p q _ (total_mask_symm reflected G H) E F]
  unfold independentCh PP EE channel weighted total select otherMask reflected legs
  simp
  <;>ring

theorem pair_conversion_zero (a e f p q : ℂ) (G : BForm) (H : ∀i j,G i j=G j i)
    (E : e^2=p^2+1) (F : f^2=q^2+1) :
    readout (mixedAction convertPair G a e f p q)=0 := by
  unfold mixedAction
  rw [actual_action_split,readout_add,independent_channels,
    gauge_forward a e f p q _ (total_mask_symm convertPair G H) E F]
  unfold independentCh PP EE channel weighted total select otherMask convertPair legs
  simp
  <;>ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.mixed_transmission
#print axioms AdS5CFT4.Perturbative.NearBMN.mixed_reflection_zero
#print axioms AdS5CFT4.Perturbative.NearBMN.pair_conversion_zero
