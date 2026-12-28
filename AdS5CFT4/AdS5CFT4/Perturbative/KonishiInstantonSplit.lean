import AdS5CFT4.Perturbative.KonishiInstantonSlice
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Set
open AdS5CFT4.Protected.Witten (E4)
private theorem reflectionMP (y : E4) :
    MeasurePreserving (fun x:E4=>y-x) volume volume := by
  simpa only [sub_eq_add_neg,Function.comp_def] using
    ((measurePreserving_add_left (volume:Measure E4) y).comp (Measure.measurePreserving_neg volume))

private theorem reflect_integral (f : E4→ℝ) (y : E4) :
    (∫ x:E4,f (y-x))=∫ x:E4,f x := by
  simp only [sub_eq_add_neg]
  rw [integral_neg_eq_self (fun x:E4=>f (y+x)) volume,integral_add_left_eq_self]

private theorem split_integral (f g : E4→ℝ) (y : E4) (H : Integrable f)
    (S : ∀ x,g x=f x+f (y-x)) :
    (∫ x:E4,g x)=2*(∫ x:E4,f x) := by
  have H2 : Integrable (fun x:E4=>f (y-x)) := (reflectionMP y).integrable_comp_of_integrable H
  calc
    _ = ∫ x:E4,f x+f (y-x) := integral_congr_ae (ae_of_all _ S)
    _ = (∫ x:E4,f x)+(∫ x:E4,f (y-x)) := integral_add H H2
    _ = (∫ x:E4,f x)+(∫ x:E4,f x) :=
      congrArg (fun z : ℝ=>(∫ x:E4,f x)+z) (reflect_integral f y)
    _ = _ := (two_mul _).symm

theorem full_mass {r : ℝ} (hr : 0<r) {y : E4} (hy : y≠0) :
    (∫ x:E4,full r y x)=2*(∫ u:E4,scaled r y u) := by
  exact (split_integral (half r y) (full r y) y (half_integrable hr hy) (split_full hr y)).trans
    (congrArg (fun z:ℝ=>2*z) (part_mass hr y).symm)

#print axioms full_mass
end AdS5CFT4.Perturbative.KonishiInstanton
