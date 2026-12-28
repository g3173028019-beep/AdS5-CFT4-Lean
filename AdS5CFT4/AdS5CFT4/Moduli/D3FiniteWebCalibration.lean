import AdS5CFT4.Moduli.MultiCenterString
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWeb
open Set Finset Real
open scoped BigOperators InnerProductSpace
variable {V E:Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def load(s t:E→V)(F:E→D3Transverse)(v:V):D3Transverse:=
  (∑e: E,if t e=v then F e else 0)-(∑e:E,if s e=v then F e else 0)
def edgeWork(s t:E→V)(F:E→D3Transverse)(X:V→D3Transverse):ℝ:=
  ∑e:E,inner ℝ (F e) (X (t e)-X (s e))
lemma incidence_work (a:E→V)(F:E→D3Transverse)(X:V→D3Transverse):
  (∑v:V,inner ℝ (∑e:E,if a e=v then F e else 0) (X v))=
    ∑e:E,inner ℝ (F e) (X (a e)):=by
  simp_rw [sum_inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single (a e)]
  · simp
  · intro v _ h;simp [Ne.symm h]
  · simp

theorem actual_work_telescopes(s t:E→V)(F:E→D3Transverse)(X:V→D3Transverse):
    edgeWork s t F X=∑v:V,inner ℝ (load s t F v) (X v):=by
  unfold edgeWork load
  simp_rw [inner_sub_right,inner_sub_left,sum_sub_distrib]
  rw [incidence_work t,incidence_work s]
lemma fixed_boundary_work(s t:E→V)(F:E→D3Transverse)(B:Finset V)(X Y:V→D3Transverse)
    (bal:∀v∉B,load s t F v=0)(same:∀v∈B,X v=Y v):edgeWork s t F X=edgeWork s t F Y:=by
  rw [actual_work_telescopes,actual_work_telescopes]
  apply sum_congr rfl
  intro v _
  by_cases h:v∈B
  · rw [same v h]
  · simp [bal v h]
lemma ray_work(s t:E→V)(F:E→D3Transverse)(X:V→D3Transverse)(ell:E→ℝ)
    (ray:∀e,X (t e)-X (s e)=ell e • F e):edgeWork s t F X=∑e:E,ell e*‖F e‖^2:=by
  unfold edgeWork
  simp_rw [ray,real_inner_smul_right,real_inner_self_eq_norm_sq]

def actualEnergySet {K:ℕ}(α h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (s t:E→V)(F:E→D3Transverse)(B:Finset V)(X₀:V→D3Transverse):Set ℝ:=
  {z | ∃ (X:V→D3Transverse) (en:E→ℝ), (∀v∈B,X v=X₀ v) ∧
      (∀e,X (s e)≠X (t e) ∧ en e∈staticStringEnergies α h P Q (X (s e)) (X (t e))) ∧
      z=∑e:E,‖F e‖*en e}

theorem actual_finite_web_minimum {K:ℕ}(Kp:0<K){α h:ℝ}(ap:0<α)(h0:0≤h)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀j,0<Q j)
    (s t:E→V)(F:E→D3Transverse)(B:Finset V)(X₀:V→D3Transverse)
    (bal:∀v∉B,load s t F v=0)(Fn:∀e,F e≠0)
    (ell:E→ℝ)(ep:∀e,0<ell e)(ray:∀e,X₀ (t e)-X₀ (s e)=ell e • F e):
    IsLeast (actualEnergySet α h P Q s t F B X₀) (stringTension α*∑e:E,ell e*‖F e‖^2):=by
  have Tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  have reg(e:E):X₀ (s e)≠X₀ (t e):=by
    intro ne
    have R:=ray e
    rw [←ne,sub_self] at R
    exact (smul_ne_zero (ep e).ne' (Fn e)) R.symm
  constructor
  · let en(e:E):ℝ:=stringTension α*‖X₀ (t e)-X₀ (s e)‖
    refine ⟨X₀,en,fun _ _=>rfl,fun e=>⟨reg e,(actual_static_minimum Kp ap h0 P Q qp (reg e)).1⟩,?_⟩
    rw [mul_sum]
    apply sum_congr rfl;intro e _
    unfold en
    rw [ray e,norm_smul,Real.norm_eq_abs,abs_of_pos (ep e)]
    ring
  · rintro z ⟨X,en,same,legs,rfl⟩
    calc
     _=stringTension α*edgeWork s t F X₀:=by rw [ray_work s t F X₀ ell ray]
     _=stringTension α*edgeWork s t F X:=by rw [fixed_boundary_work s t F B X X₀ bal same]
     _≤stringTension α*(∑e:E,‖F e‖*‖X (t e)-X (s e)‖):=
       mul_le_mul_of_nonneg_left (sum_le_sum (fun e _=>real_inner_le_norm _ _)) Tp.le
     _=∑e:E,‖F e‖*(stringTension α*‖X (t e)-X (s e)‖):=by
       rw [mul_sum];apply sum_congr rfl;intro e _;ring
     _≤_:=sum_le_sum fun e _=>mul_le_mul_of_nonneg_left
        ((actual_static_minimum Kp ap h0 P Q qp (legs e).1).2 (legs e).2) (norm_nonneg _)

theorem no_closed_calibrated_web [Nonempty E](s t:E→V)(F:E→D3Transverse)(X:V→D3Transverse)
    (ell:E→ℝ)(ep:∀e,0<ell e)(Fn:∀e,F e≠0)(bal:∀v,load s t F v=0):
    ¬(∀e,X (t e)-X (s e)=ell e • F e):=by
  intro ray
  have Z:edgeWork s t F X=0:=by rw [actual_work_telescopes];simp [bal]
  rw [ray_work s t F X ell ray] at Z
  have P:0<∑e:E,ell e*‖F e‖^2:=sum_pos (fun e _=>mul_pos (ep e) (pow_pos (norm_pos_iff.mpr (Fn e)) 2)) univ_nonempty
  linarith
#print axioms actual_work_telescopes
#print axioms actual_finite_web_minimum
#print axioms no_closed_calibrated_web
end AdS5CFT4.Moduli.FiniteWeb
