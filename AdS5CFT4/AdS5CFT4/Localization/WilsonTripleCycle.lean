import AdS5CFT4.Localization.WilsonTriplePair
/-! Every term of the original three-point determinant has an
actual integrable three-slot product. The physical connected
three-circle readout is an exact finite orbital cycle, with all
disconnected terms removed. -/
noncomputable section
open Real MeasureTheory Finset Matrix
namespace AdS5CFT4.Localization.WilsonTriple
open JointHermite JointHermite3 HermiteKernel

def slots{N:ℕ}(t u v:ℝ)(r:Fin 6→Fin N)(p:tripleR):ℝ:=
  slot t (r 0) (r 1) p.1.1*slot u (r 2) (r 3) p.1.2*slot v (r 4) (r 5) p.2
theorem slots_int{N:ℕ}(t u v:ℝ)(r:Fin 6→Fin N):Integrable (slots t u v r) tripleMeasure:=
  ((slot_int t (r 0) (r 1)).mul_prod (slot_int u (r 2) (r 3))).mul_prod (slot_int v (r 4) (r 5))
theorem slots_integral{N:ℕ}(t u v:ℝ)(r:Fin 6→Fin N):
    (∫p,slots t u v r p ∂tripleMeasure)=entry t (r 0) (r 1)*entry u (r 2) (r 3)*entry v (r 4) (r 5):=by
  unfold slots tripleMeasure entry
  rw [integral_prod_mul (μ:=plane) (ν:=stdGaussian)
    (fun p:ℝ×ℝ↦slot t (r 0) (r 1) p.1*slot u (r 2) (r 3) p.2) (slot v (r 4) (r 5)),
    integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian) (slot t (r 0) (r 1)) (slot u (r 2) (r 3))]

def slotSum{N:ℕ}(t u v:ℝ)(r:Fin N→Fin N→Fin N→Fin 6→Fin N)(p:tripleR):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑k:Fin N,slots t u v (r i j k) p
def entrySum{N:ℕ}(t u v:ℝ)(r:Fin N→Fin N→Fin N→Fin 6→Fin N):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t (r i j k 0) (r i j k 1)*entry u (r i j k 2) (r i j k 3)*
    entry v (r i j k 4) (r i j k 5)
theorem slotSum_int{N:ℕ}(t u v:ℝ)(r:Fin N→Fin N→Fin N→Fin 6→Fin N):
    Integrable (slotSum t u v r) tripleMeasure:=
  integrable_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦slots_int t u v _)))
theorem slotSum_integral{N:ℕ}(t u v:ℝ)(r:Fin N→Fin N→Fin N→Fin 6→Fin N):
    (∫p,slotSum t u v r p ∂tripleMeasure)=entrySum t u v r:=by
  unfold slotSum entrySum
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦slots_int t u v _)))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦slots_int t u v _))]
  apply sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _↦slots_int t u v _)]
  apply sum_congr rfl
  intro k _
  exact slots_integral t u v _

theorem Kexpand(N:ℕ)(s x y z w r q:ℝ):
    s*(kernel N x y*kernel N z w*kernel N r q)=
      ∑i:Fin N,∑j:Fin N,∑k:Fin N,s*(JointHermite.orbital i x*JointHermite.orbital i y)*
        (JointHermite.orbital j z*JointHermite.orbital j w)*(JointHermite.orbital k r*JointHermite.orbital k q):=by
  simp_rw [kernel_gram]
  rw [←triple_product_sum]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

def direct3(N:ℕ)(t u v:ℝ)(p:tripleR):ℝ:=
  c t u v p*(kernel N p.1.1 p.1.1*kernel N p.1.2 p.1.2*kernel N p.2 p.2)
def cross12(N:ℕ)(t u v:ℝ)(p:tripleR):ℝ:=
  c t u v p*(kernel N p.1.1 p.1.2*kernel N p.1.1 p.1.2*kernel N p.2 p.2)
def cross13(N:ℕ)(t u v:ℝ)(p:tripleR):ℝ:=
  c t u v p*(kernel N p.1.1 p.2*kernel N p.1.1 p.2*kernel N p.1.2 p.1.2)
def cross23(N:ℕ)(t u v:ℝ)(p:tripleR):ℝ:=
  c t u v p*(kernel N p.1.1 p.1.1*kernel N p.1.2 p.2*kernel N p.1.2 p.2)
def cycle3(N:ℕ)(t u v:ℝ)(p:tripleR):ℝ:=
  c t u v p*(kernel N p.1.1 p.1.2*kernel N p.1.2 p.2*kernel N p.2 p.1.1)

theorem direct_eq(N:ℕ)(t u v:ℝ):direct3 N t u v=
    slotSum t u v (fun i j k:Fin N↦![i,i,j,j,k,k]):=by
  funext p
  rw [direct3,Kexpand]
  unfold slotSum
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [slots,slot,c] <;>ring
theorem cross12_eq(N:ℕ)(t u v:ℝ):cross12 N t u v=
    slotSum t u v (fun i j k:Fin N↦![i,j,i,j,k,k]):=by
  funext p
  rw [cross12,Kexpand]
  unfold slotSum
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [slots,slot,c] <;>ring
theorem cross13_eq(N:ℕ)(t u v:ℝ):cross13 N t u v=
    slotSum t u v (fun i j k:Fin N↦![i,j,k,k,i,j]):=by
  funext p
  rw [cross13,Kexpand]
  unfold slotSum
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [slots,slot,c] <;>ring
theorem cross23_eq(N:ℕ)(t u v:ℝ):cross23 N t u v=
    slotSum t u v (fun i j k:Fin N↦![i,i,j,k,j,k]):=by
  funext p
  rw [cross23,Kexpand]
  unfold slotSum
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [slots,slot,c] <;>ring
theorem cycle_eq(N:ℕ)(t u v:ℝ):cycle3 N t u v=
    slotSum t u v (fun i j k:Fin N↦![i,k,i,j,j,k]):=by
  funext p
  rw [cycle3,Kexpand]
  unfold slotSum
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [slots,slot,c] <;>ring

theorem entry_sym{N:ℕ}(t:ℝ)(i j:Fin N):entry t i j=entry t j i:=by
  unfold entry
  apply integral_congr_ae
  filter_upwards with p
  unfold slot
  ring

def cycleRead(N:ℕ)(t u v:ℝ):ℝ:=∫p,cycle3 N t u v p ∂tripleMeasure
theorem C_entry(N:ℕ)(t u v:ℝ):
    cycleRead N t u v=∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i k*entry u i j*entry v j k:=by
  unfold cycleRead
  rw [cycle_eq,slotSum_integral]
  rfl
theorem direct_read(N:ℕ)(t u v:ℝ):
    (∫p,direct3 N t u v p ∂tripleMeasure)=A N t*A N u*A N v:=by
  rw [direct_eq,slotSum_integral,A_entry,A_entry,A_entry]
  change (∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i i*entry u j j*entry v k k)=_
  exact triple_product_sum (fun i:Fin N↦entry t i i) (fun j:Fin N↦entry u j j) (fun k:Fin N↦entry v k k)
theorem cross12_read(N:ℕ)(t u v:ℝ):
    (∫p,cross12 N t u v p ∂tripleMeasure)=B N t u*A N v:=by
  rw [cross12_eq,slotSum_integral,B_entry,A_entry]
  unfold entrySum
  change (∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i j*entry u i j*entry v k k)=_
  calc
    _=∑i:Fin N,∑j:Fin N,∑k:Fin N,(entry t i j*entry u j i)*entry v k k:=by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
      rw [entry_sym u i j]
    _=_:=by simp_rw [←mul_sum,←sum_mul]
theorem cross13_read(N:ℕ)(t u v:ℝ):
    (∫p,cross13 N t u v p ∂tripleMeasure)=B N t v*A N u:=by
  rw [cross13_eq,slotSum_integral,B_entry,A_entry]
  unfold entrySum
  change (∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i j*entry u k k*entry v i j)=_
  calc
    _=∑i:Fin N,∑j:Fin N,∑k:Fin N,(entry t i j*entry v j i)*entry u k k:=by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
      rw [entry_sym v i j];ring
    _=_:=by simp_rw [←mul_sum,←sum_mul]
theorem cross23_read(N:ℕ)(t u v:ℝ):
    (∫p,cross23 N t u v p ∂tripleMeasure)=A N t*B N u v:=by
  rw [cross23_eq,slotSum_integral,A_entry,B_entry]
  unfold entrySum
  change (∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i i*entry u j k*entry v j k)=_
  calc
    _=∑i:Fin N,∑j:Fin N,∑k:Fin N,entry t i i*(entry u j k*entry v k j):=by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
      rw [entry_sym v j k];ring
    _=_:=by simp_rw [←mul_sum,←sum_mul]
#print axioms C_entry
#print axioms direct_read
#print axioms cross13_read
end AdS5CFT4.Localization.WilsonTriple
