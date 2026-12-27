import ReinasOperador.EnunciadosCierre
import ReinasOperador.Enlace
import ReinasOperador.Raiz
import ReinasOperador.Fila
import ReinasGanancia.Final

namespace ReinasOperador
open Finset ReinasExistencia ReinasAnaliticas ReinasGanancia ReinasTaylor

theorem paquetesDeFila : LeyPaquetesDeFila := by
  rintro D ⟨lam,cara,fuera,σ,hl,hc,hf,hw⟩
  refine ⟨lam,cara,fuera,σ,hl,hc,hf,?_⟩
  intro K J hk hs
  obtain ⟨C,A,c,d,E,N,hC,hA,pc,pd,hE,h⟩ := hw K J hk hs
  refine ⟨C,A,c,d,E,N,hC,hA,pc,pd,hE,?_⟩
  intro n hn hp
  obtain ⟨h0,rutas⟩ := h n hn hp
  refine ⟨h0,?_⟩
  intro i hi hw r
  obtain ⟨ht,ht',filas,bueno,malo⟩ := rutas i hi hw
  refine ⟨ht,ht',?_,bueno,malo⟩
  intro t hti j hj
  obtain ⟨m,a,s,e,ha,hs1,hesc,hcu,hex,hm,hta,hre,heq⟩ := filas t hti j hj
  obtain ⟨pos,err⟩ := filaLocal r t j hp ha hs1 hesc hcu hex hm hre heq
  exact ⟨pos,err.trans (mul_le_mul_of_nonneg_right hta (by positivity))⟩

theorem sumaRed : LeySumaRed := by
  intro p s f h
  have sel (i : ℕ) : ∃ a, i ∈ s → Corte (f i) a p := by
    by_cases hi : i ∈ s
    · obtain ⟨a,ha⟩ := h i hi
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  let a := fun i => Classical.choose (sel i)
  have ha : ∀ i ∈ s, Corte (f i) (a i) p := fun i => Classical.choose_spec (sel i)
  refine ⟨fun j n => ∑ i ∈ s, a i j n,?_,?_⟩
  · intro j hj
    exact sumaCiclica s (fun i => a i j) (fun i hi => (ha i hi).1 j hj)
  have err := finitosErrores (r:=p+1) s (fun i n => f i n - sumaMalla (a i) p n)
    (fun i hi => (ha i hi).2)
  have eq (n : ℕ) : (∑ i ∈ s, (f i n - sumaMalla (a i) p n)) =
      (∑ i ∈ s, f i n) - sumaMalla (fun j m => ∑ i ∈ s, a i j m) p n := by
    unfold sumaMalla
    rw [sum_sub_distrib, sum_comm (s:=s) (t:=range (p+1))]
    simp only [Finset.sum_div]
  simp_rw [eq] at err
  exact err

theorem rama : LeyRama := by
  intro P p f hp ht
  induction ht with
  | anterior h => exact ramas hp h
  | suma s f _ ih => exact sumaRed _ s f ih
  | producto h _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a,corteRed h a ha⟩
  | paso g h _ ih =>
    apply arbol (d:=2)
    apply Arbol.paso g h
    intro i hi
    obtain ⟨a,hc,er⟩ := ih i hi
    exact Arbol.paso a er (fun j hj => Arbol.hoja (hc j hj))

theorem cierre : LeyCierre := by
  intro P D P₀ det L γ ℓ a B T hp hf hr hs ha hg
  have r := raizOperador D P₀ det L γ ℓ a B T hr hs ha
  have m : Mallas (junta a B) := fun j hj p => rama hp (hg j hj p)
  obtain ⟨_,hq,tr⟩ := transferenciaPerdidas D ℓ (junta a B) r (paquetesDeFila D hf) m
  obtain ⟨A,_,dev,_⟩ := existenciaLocal _ _ tr m
  exact ⟨hq,serieZ _ (Diagonal A) dev⟩
end ReinasOperador
