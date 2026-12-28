import AdS5CFT4.Protected.C4G3WedgeSupport
/-! Original C4 ∧ G3 ∧ G3 top-form sum over all surviving wedge
partitions. The preceding exhaustive support theorem gives the
physical index set, with one representative of each complementary
partition. Both antisymmetric mixed terms are retained. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Complex Finset
open scoped Classical

def topWedge(p:ℕ)(A B:Coeff):ℂ:=
 ∑K:Slot,if K.card=p then (sort5 K Kᶜ:ℂ)*A K*B Kᶜ else 0

def angularDensity(L:ℝ)(U V:Chart→ℂ)(y:Chart):ℂ:=
 (((sScale L y)^3:ℝ):ℂ)*∑i:Idx,partDeriv U y i*partDeriv V y i

def top30(L:ℝ)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart):ℂ:=
 ∑K:Slot,if K.card=3 then
  ∑i:Idx,originalSlot L h U Y Z B C x ∅ ((univ:Slot).erase i) K ∅ Kᶜ {i}
 else 0

def top21(L:ℝ)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart):ℂ:=
 ∑K:Slot,if K.card=2 then
  ∑i:Idx,originalSlot L h U Y Z B C x ∅ ((univ:Slot).erase i) K {i} Kᶜ ∅
 else 0

def physicalTop(L:ℝ)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart):ℂ:=
 top30 L h U Y Z B C x+top21 L h U Y Z B C x

theorem top30_read{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 top30 L h U Y Z B C x=h x.1*Y x.2*topWedge 3 (d5 B x.1) (C x.1)*angularDensity L U Z x.2:=by
 unfold top30 topWedge
 rw [mul_sum,sum_mul]
 apply sum_congr rfl
 intro K _
 by_cases K3:K.card=3
 · rw [if_pos K3,if_pos K3]
   unfold angularDensity
   simp_rw [mul_assoc,mul_sum]
   apply sum_congr rfl
   intro i _
   rw [actual_30_21 hL _ _ _ _ _ _ _ _ _ K3 hB hC hY hZ]
   ring
 · simp [K3]

theorem top21_read{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 top21 L h U Y Z B C x= -h x.1*Z x.2*topWedge 2 (B x.1) (d5 C x.1)*angularDensity L U Y x.2:=by
 unfold top21 topWedge
 rw [mul_sum,sum_mul]
 apply sum_congr rfl
 intro K _
 by_cases K2:K.card=2
 · rw [if_pos K2,if_pos K2]
   unfold angularDensity
   simp_rw [mul_assoc,mul_sum]
   apply sum_congr rfl
   intro i _
   rw [actual_21_30 hL _ _ _ _ _ _ _ _ _ K2 hB hC hY hZ]
   ring
 · simp [K2]

theorem physical_top_read{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 physicalTop L h U Y Z B C x=
 h x.1*(Y x.2*topWedge 3 (d5 B x.1) (C x.1)*angularDensity L U Z x.2-
 Z x.2*topWedge 2 (B x.1) (d5 C x.1)*angularDensity L U Y x.2):=by
 unfold physicalTop
 rw [top30_read hL _ _ _ _ _ _ _ hB hC hY hZ,top21_read hL _ _ _ _ _ _ _ hB hC hY hZ]
 ring

#print axioms physical_top_read
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
