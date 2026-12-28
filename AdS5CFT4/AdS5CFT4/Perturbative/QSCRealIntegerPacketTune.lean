import AdS5CFT4.Perturbative.QSCRealIntegerPacket

/-! Literal source-transport of the actual finite
seed packet under a tuned Laurent coefficient.
Expose its real packet and remainder explicitly,
avoiding a new existential choice of the seed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open scoped ComplexConjugate

def ColumnSeed.changeSources {p r p' r':ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(P:p=p')(R:r=r'):ColumnSeed p' r' m h v k where
  B:=S.B
  analytic:=S.analytic
  atZero:=S.atZero
  rem:=S.rem
  regular:=S.regular
  factor:=fun w a=>by rw [←P,←R];exact S.factor w a

def packetPerturbDirection(g d:ℝ)(k:ℕ)(j:Fin 4)(t:ℂ):ℂ→Vec4:=
  resonantReducedDirection g k (t • (kinLeading (kinInputA d) d).col j)

theorem packetPerturb_srcP(g d:ℝ)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ):
    sourceShift (reducedLaurentP g f) (packetPerturbDirection g d k j t) k=
      reducedLaurentP g (integerLaurentShift g d (kinInputA d) k j f t):=
  (resonant_actual_source_shift g k (t • (kinLeading (kinInputA d) d).col j) f).symm

theorem packetPerturb_srcR(g d:ℝ)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ):
    sourceShift (fun w=>chiAction (reducedLaurentP g f w)) (fun w=>chiAction (packetPerturbDirection g d k j t w)) k=
      (fun w=>chiAction (reducedLaurentP g (integerLaurentShift g d (kinInputA d) k j f t) w)):=by
  rw [←chiAction_sourceShift,packetPerturb_srcP]

def packetRawPerturb(g d:ℝ)(G:0<g)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)
    (P:EvenAnalytic (reducedLaurentP g f))(S:IntegerPacket (reducedLaurentP g f) (kinInputA d) d k):
    ∀b:Fin 4,ColumnSeed (sourceShift (reducedLaurentP g f) (packetPerturbDirection g d k j t) k)
      (sourceShift (fun w=>chiAction (reducedLaurentP g f w)) (fun w=>chiAction (packetPerturbDirection g d k j t w)) k)
      kinM (kinH d b) ((kinLeading (kinInputA d) d).col b) k:=
  fun b=>(S b).sourcePerturb (packetPerturbDirection g d k j t) (fun w=>chiAction (packetPerturbDirection g d k j t w))
    P (chiAction_even_analytic _ P) (resonant_direction_even g G k _) (chiAction_even_analytic _ (resonant_direction_even g G k _))

def packetPerturb(g d:ℝ)(G:0<g)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)
    (P:EvenAnalytic (reducedLaurentP g f))(S:IntegerPacket (reducedLaurentP g f) (kinInputA d) d k):
    IntegerPacket (reducedLaurentP g (integerLaurentShift g d (kinInputA d) k j f t)) (kinInputA d) d k:=
  fun b=>(packetRawPerturb g d G k j f t P S b).changeSources
    (packetPerturb_srcP g d k j f t) (packetPerturb_srcR g d k j f t)

theorem packetPerturb_obstruction(g d:ℝ)(G:0<g)(D:4<d)(k:ℕ)(K:0<k)(i j:Fin 4)
    (f:Fin 4→ℂ→ℂ)(t:ℂ)(P:EvenAnalytic (reducedLaurentP g f))(P0:reducedLaurentP g f 0=kinInputA d)
    (S:IntegerPacket (reducedLaurentP g f) (kinInputA d) d k):
    leadingObstruction (kinInputA d) d j (packetPerturb g d G k j f t P S i)=
      leadingObstruction (kinInputA d) d j (S i)+I*t*resonantSlope i j:=by
  have R0:chiAction (reducedLaurentP g f 0)=chiAction (kinInputA d):=congrArg chiAction P0
  have DP0:packetPerturbDirection g d k j t 0=t • (kinLeading (kinInputA d) d).col j:=resonant_direction_zero g G k _
  have DR0:chiAction (packetPerturbDirection g d k j t 0)=chiAction (t • (kinLeading (kinInputA d) d).col j):=
    congrArg chiAction DP0
  exact generic_resonance_variation (S i) K D (kinInputA_products d) P (chiAction_even_analytic _ P)
    P0 R0 t _ _ (resonant_direction_even g G k _) (chiAction_even_analytic _ (resonant_direction_even g G k _)) DP0 DR0

theorem packetPerturb_B(g d:ℝ)(G:0<g)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)
    (P:EvenAnalytic (reducedLaurentP g f))(S:IntegerPacket (reducedLaurentP g f) (kinInputA d) d k)(i:Fin 4):
    (packetPerturb g d G k j f t P S i).B=(S i).B:=rfl

def realTuneParam {p:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:RealIntegerPacket p d k)(i j:Fin 4):ℂ:=
  I*leadingObstruction (kinInputA d) d j (S.val i)/resonantSlope i j

def realTunedPacket(g d:ℝ)(G:0<g)(k:ℕ)(i j:Fin 4)(f:Fin 4→ℂ→ℂ)
    (P:EvenAnalytic (reducedLaurentP g f))(S:RealIntegerPacket (reducedLaurentP g f) d k):
    RealIntegerPacket (reducedLaurentP g (integerLaurentShift g d (kinInputA d) k j f (realTuneParam S i j))) d k :=
by
  refine ⟨packetPerturb g d G k j f (realTuneParam S i j) P S.val,?_⟩
  intro b
  rw [packetPerturb_B g d G k j f (realTuneParam S i j) P S.val b]
  exact S.property b

theorem realTuned_obstruction(g d:ℝ)(G:0<g)(D:4<d)(k:ℕ)(K:0<k)(i j:Fin 4)
    (f:Fin 4→ℂ→ℂ)(P:EvenAnalytic (reducedLaurentP g f))(P0:reducedLaurentP g f 0=kinInputA d)
    (S:RealIntegerPacket (reducedLaurentP g f) d k):
    leadingObstruction (kinInputA d) d j ((realTunedPacket g d G k i j f P S).val i)=0:=by
  have H:=packetPerturb_obstruction g d G D k K i j f (realTuneParam S i j) P P0 S.val
  change leadingObstruction (kinInputA d) d j ((realTunedPacket g d G k i j f P S).val i)=_ at H
  rw [H]
  unfold realTuneParam
  field_simp [resonantSlope_ne i j]
  simp [I_sq]

theorem realTuneParam_imaginary(g d:ℝ)(D:4<d)(k:ℕ)(i j:Fin 4)(f:Fin 4→ℂ→ℂ)
    (FR:LaurentReality kinRealitySign f)(S:RealIntegerPacket (reducedLaurentP g f) d k):
    conj (realTuneParam S i j)= -(realTuneParam S i j):=
  tuned_parameter_imaginary S.val S.property D (reduced_laurent_reality_germ _ _ FR g) i j

theorem realTuneSource_Reality(g d:ℝ)(D:4<d)(k:ℕ)(i j:Fin 4)(f:Fin 4→ℂ→ℂ)
    (FR:LaurentReality kinRealitySign f)(S:RealIntegerPacket (reducedLaurentP g f) d k):
    LaurentReality kinRealitySign (integerLaurentShift g d (kinInputA d) k j f (realTuneParam S i j)):=
  resonant_shift_preserves_reality g d k j f _ FR (realTuneParam_imaginary g d D k i j f FR S)

#print axioms packetPerturb_obstruction
#print axioms realTuned_obstruction
#print axioms realTuneSource_Reality
end AdS5CFT4.Perturbative.QSC.MixedQ
