import AdS5CFT4.SUSY.StringFlatLattice

/-! # Every one-loop pole contributes to a genuine continuous density
At the AdS location s_k=4+2k the residue is twice the value of the
channel's full polynomial. Scale its position by 2N and its weight by
1/(2N^{d+1}). Weak convergence on a unit window is tested against
arbitrary continuous functions, not just pointwise convergence of the
residues. Only the higher-twist 22pp supergravity projection remains
input in the triangle; the bubble uses the independent tree Γ kernel. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StringFlat
open MixedString

def mass (d:ℕ)(P:ℂ→ℂ)(φ:ℝ→ℂ)(N:ℕ):ℂ:=
  ∑k∈range N, ((1/(N:ℝ):ℝ):ℂ)*((N:ℂ)⁻¹^d*((2*P (4+2*k))/2))*φ (tag N k)

theorem scaled_tag {N:ℕ}(n:0<N)(k:ℕ):
    (N:ℂ)*(2*(tag N k:ℂ))=4+2*(k:ℂ):=by
  unfold tag;push_cast;field_simp [show (N:ℂ)≠0 by exact_mod_cast n.ne'];ring

theorem measures {φ:ℝ→ℂ}(C:Continuous φ):
    Tendsto (mass 4 T φ) atTop (𝓝 (∫x in (0:ℝ)..1,headT (2*x)*φ x)) ∧
    Tendsto (mass 7 B φ) atTop (𝓝 (∫x in (0:ℝ)..1,headB (2*x)*φ x)):=by
  let FT:ℝ×ℝ→ℂ:=fun u↦homogeneousT (2*u.1) u.2*φ u.1
  let FB:ℝ×ℝ→ℂ:=fun u↦homogeneousB (2*u.1) u.2*φ u.1
  have H:=mesh_tendsto (F:=FT) (by dsimp [FT,homogeneousT];fun_prop)
  have I:=mesh_tendsto (F:=FB) (by dsimp [FB,homogeneousB];fun_prop)
  have E (x:ℝ):FT (x,0)=headT (2*x)*φ x:=by simp [FT,(head _).1]
  have D (x:ℝ):FB (x,0)=headB (2*x)*φ x:=by simp [FB,(head _).2]
  simp_rw [E] at H;simp_rw [D] at I
  constructor
  · apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N n
    unfold meshRead mass;apply sum_congr rfl;intro k hk;dsimp [FT];push_cast
    rw [one_div,←(hom _ (N:ℂ) (by exact_mod_cast n.ne')).1,scaled_tag n];ring
  · apply I.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N n
    unfold meshRead mass;apply sum_congr rfl;intro k hk;dsimp [FB];push_cast
    rw [one_div,←(hom _ (N:ℂ) (by exact_mod_cast n.ne')).2,scaled_tag n];ring

/-- One physical four-point correlator supplies the actual residues which
are averaged here. A local polynomial does not change any one of them. -/
theorem poles (n:ℕ):
    Tendsto (fun h:ℂ↦2*h*polar pubT 2 (4+2*n+2*h)) OneLoopLC.hole (𝓝 (2*T (4+2*n))) ∧
    Tendsto (fun h:ℂ↦2*h*polar pubB 1 (4+2*n+2*h)) OneLoopLC.hole (𝓝 (2*B (4+2*n))):=by
  have H:=residue (f:=pubT) 2 n (by unfold pubT;fun_prop)
  have E:=residue (f:=pubB) 1 n (by unfold pubB;fun_prop)
  constructor
  · convert H using 2;unfold T;ring
  · convert E using 2;unfold B;ring

#print axioms measures
#print axioms poles
end AdS5CFT4.SUSY.StringFlat
