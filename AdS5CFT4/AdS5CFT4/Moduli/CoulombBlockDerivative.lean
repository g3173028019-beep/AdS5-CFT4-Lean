import AdS5CFT4.Moduli.CoulombGaugeFixedTen
import Mathlib.LinearAlgebra.Matrix.Reindex
/-! Actual finite-color block decomposition, including non-Abelian
light fields within each part. Use a genuine color equivalence to
return rectangular matrices to the original N+M fundamental trace;
no flattening index is assumed to preserve a derivative automatically. -/
namespace AdS5CFT4.Moduli.CoulombBlock
open Matrix Gauge
variable {R:Type*}[CommRing R]{N M:ℕ}
abbrev Rect (N M:ℕ) (R:Type*) :=Matrix (Fin N) (Fin M) R
abbrev Joined (N M:ℕ)(R:Type*):=Matrix (Fin N⊕Fin M) (Fin N⊕Fin M) R

def lift (e:Fin N⊕Fin M≃Fin (N+M)):Joined N M R≃+*Colour (N+M) R:=Matrix.reindexRingEquiv R e

def bd(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R):Colour (N+M) R:=
    lift e (fromBlocks A 0 0 B)
def od(e:Fin N⊕Fin M≃Fin (N+M))(Z:Rect N M R)(W:Rect M N R):Colour (N+M) R:=
    lift e (fromBlocks 0 Z W 0)
def light(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R):Bosons (N+M) R:=fun i=>bd e (A i) (B i)
def heavy(e:Fin N⊕Fin M≃Fin (N+M))(Z:Label→Rect N M R)(W:Label→Rect M N R):Bosons (N+M) R:=fun i=>od e (Z i) (W i)

def rectBaseD(p:Chart R)(i:Label)(X:Rect N M R):Rect N M R:=fun a b=>baseD p i (X a b)

theorem rect_baseD_square(p:Chart R)(i:Label)(X:Colour N R):rectBaseD p i X=slotD p i X:=by
  ext a b;cases i <;>rfl

theorem slotD_lift(p:Chart R)(i:Label)(e:Fin N⊕Fin M≃Fin (N+M))(X:Joined N M R):
    slotD p i (lift e X)=lift e (fun a b=>baseD p i (X a b)):=by
  ext a b;cases i <;>rfl

theorem slotD_bd(p:Chart R)(i:Label)(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R):
    slotD p i (bd e A B)=bd e (slotD p i A) (slotD p i B):=by
  unfold bd
  rw [slotD_lift]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks,←rect_baseD_square,rectBaseD]

theorem slotD_od(p:Chart R)(i:Label)(e:Fin N⊕Fin M≃Fin (N+M))(Z:Rect N M R)(W:Rect M N R):
    slotD p i (od e Z W)=od e (rectBaseD p i Z) (rectBaseD p i W):=by
  unfold od
  rw [slotD_lift]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks,rectBaseD]

theorem blocks_add(e:Fin N⊕Fin M≃Fin (N+M))(A A':Colour N R)(B B':Colour M R):
    bd e A B+bd e A' B'=bd e (A+A') (B+B'):=by
  unfold bd
  rw [←map_add]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks]
theorem rects_add(e:Fin N⊕Fin M≃Fin (N+M))(Z Z':Rect N M R)(W W':Rect M N R):
    od e Z W+od e Z' W'=od e (Z+Z') (W+W'):=by
  unfold od
  rw [←map_add]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks]
theorem blocks_sub(e:Fin N⊕Fin M≃Fin (N+M))(A A':Colour N R)(B B':Colour M R):
    bd e A B-bd e A' B'=bd e (A-A') (B-B'):=by
  unfold bd
  rw [←map_sub]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks]
theorem rects_sub(e:Fin N⊕Fin M≃Fin (N+M))(Z Z':Rect N M R)(W W':Rect M N R):
    od e Z W-od e Z' W'=od e (Z-Z') (W-W'):=by
  unfold od
  rw [←map_sub]
  congr 1
  ext a b;cases a <;>cases b <;>simp [Matrix.fromBlocks]
theorem bd_bd(e:Fin N⊕Fin M≃Fin (N+M))(A A':Colour N R)(B B':Colour M R):
    bd e A B*bd e A' B'=bd e (A*A') (B*B'):=by
  unfold bd
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp
theorem bd_od(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R)(Z:Rect N M R)(W:Rect M N R):
    bd e A B*od e Z W=od e (A*Z) (B*W):=by
  unfold bd od
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp
theorem od_bd(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R)(Z:Rect N M R)(W:Rect M N R):
    od e Z W*bd e A B=od e (Z*B) (W*A):=by
  unfold bd od
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp
theorem od_od(e:Fin N⊕Fin M≃Fin (N+M))(Z Z':Rect N M R)(W W':Rect M N R):
    od e Z W*od e Z' W'=bd e (Z*W') (W*Z'):=by
  unfold bd od
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp

def rectAdj(A:Colour N R)(B:Colour M R)(Z:Rect N M R):Rect N M R:=A*Z-Z*B
def rectCoupled(p:Chart R)(A:Bosons N R)(B:Bosons M R)(i:Label)(Z:Rect N M R):Rect N M R:=
    rectBaseD p i Z+rectAdj (A i) (B i) Z

theorem literal_bifundamental(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (i:Label)(Z:Rect N M R)(W:Rect M N R):
    coupled p (light e A B) i (od e Z W)=od e (rectCoupled p A B i Z) (rectCoupled p B A i W):=by
  unfold coupled light bracket rectCoupled rectAdj
  rw [slotD_od,bd_od,od_bd,rects_sub,rects_add]

theorem literal_block_field(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)(i j:Label):
    tensor p (light e A B) i j=bd e (tensor p A i j) (tensor p B i j):=by
  unfold tensor light bracket
  rw [slotD_bd,slotD_bd,bd_bd,bd_bd,blocks_sub,blocks_sub,blocks_add]

theorem actual_scalar_slot(p:Chart R)(A:Bosons N R)(B:Bosons M R)(I:ScalarLabel)(Z:Rect N M R):
    rectCoupled p A B (.inr I) Z=A (.inr I)*Z-Z*B (.inr I):=by
  unfold rectCoupled rectAdj
  have h:rectBaseD p (.inr I) Z=0:=by ext; rfl
  rw [h,zero_add]
#print axioms literal_bifundamental
#print axioms literal_block_field
#print axioms actual_scalar_slot
end AdS5CFT4.Moduli.CoulombBlock
