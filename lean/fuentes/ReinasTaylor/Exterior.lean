import ReinasTaylor.EnunciadosExterior
import ReinasTaylor.Indices
import ReinasTaylor.Malla
import ReinasExistencia.Enteros
import ReinasExistencia.Fases

namespace ReinasTaylor
open ReinasExistencia ReinasAnaliticas Finset

theorem mallaFija : LeyFija := fijaCon datosRed
theorem pieza : LeyPieza := piezaCon datosRed
theorem perfil : LeyPerfil := perfilCon datosRed

theorem exterior : LeyExterior := by
  intro ι S g f d p N L B M w hp hw hL hB hM tam h
  have ex (n : ℕ) (i : ι n) : ∃ F : Campos,
      N ≤ n → 0 < n → i ∈ S n →
      F 0 (g n i).iz = 0 ∧ F 1 = f n i ∧ Acotado p (g n i).iz (g n i).de M F := by
    classical
    by_cases t : N ≤ n ∧ 0 < n ∧ i ∈ S n
    · obtain ⟨G,h0,h1,ha,_⟩ := (h n t.1 t.2.1 i t.2.2).2
      exact ⟨G,fun _ _ _ => ⟨h0,h1,ha⟩⟩
    · exact ⟨fun _ _ => 0,fun hn hx hi => (t ⟨hn,hx,hi⟩).elim⟩
  choose F hF using ex
  have hc : 0 ≤ carga p w := sum_nonneg (fun _ _ => abs_nonneg _)
  have hcost : 0 ≤ (B+2)*carga p w*M := by positivity
  have he (n : ℕ) (hn : N ≤ n) (hx : 0 < n) (i : ι n) (hi : i ∈ S n) :
      |valorExterior g f n i -
        ∑ s ∈ range (p+1), coefExterior g F w s n i / (n:ℝ)^s| ≤
        (B+2)*carga p w*M/(n:ℝ)^(p+1) := by
    obtain ⟨_,hf,ha⟩ := hF n i hn hx hi
    have ha' := (mallaFija (g n i) ha hw hp).2 n hx
    rw [hf] at ha'
    apply ha'.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add ((h n hn hx i hi).1) le_rfl) hc) hM)
      (by positivity)
  exact ⟨F,fun n hn hx i hi => hF n i hn hx hi,
    fibras S d p N _ L _ _ hcost hL tam he,
    nodo S d p N _ L _ _ hcost hL tam he⟩

theorem erroresEn {ι : Type} {r : ℕ} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, ErrorO r (f i)) : ErrorO r (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact sumarError (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem ciclosFinitos {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Ciclica (a i)) : Ciclica (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun n => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,hf⟩ := h i (mem_insert_self _ _)
    obtain ⟨q,hq,hg⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨q*p,Nat.mul_pos hq hp,?_⟩
    intro n
    have h1 := repeticionMalla hf q n
    have h2 := repeticionMalla hg p n
    rw [Nat.mul_comm p q] at h2
    dsimp only
    rw [sum_insert hi, sum_insert hi, h1]
    exact congrArg (fun x => a i n + x) h2

theorem piezas : LeyPiezas := by
  intro p f h
  induction h with
  | tramo g f M hs =>
    obtain ⟨A,_,hc⟩ := corteFijo datosRed g (Nat.succ_pos p) hs
    exact ⟨A,truncacionCorte hc (Nat.le_succ p)⟩
  | punto f hf =>
    simpa only [pow_one] using arbol (arbol_monomio hf 1 p)
  | @suma ι s f _ ih =>
    classical
    have data (i : ι) : ∃ a, i ∈ s → Corte (f i) a p := by
      by_cases hi : i ∈ s
      · obtain ⟨a,ha⟩ := ih i hi
        exact ⟨a,fun _ => ha⟩
      · exact ⟨fun _ _ => 0,fun h => (hi h).elim⟩
    choose A hA using data
    let a := fun j n => ∑ i ∈ s, A i j n
    have cyc (j : ℕ) (hj : j ≤ p) : Ciclica (a j) :=
      ciclosFinitos s (fun i => A i j) (fun i hi => (hA i hi).1 j hj)
    have err := erroresEn s (fun i n => f i n - sumaMalla (A i) p n)
      (r:=p+1) (fun i hi => (hA i hi).2)
    refine ⟨a,cyc,?_⟩
    convert err using 1
    funext n
    simp only [a,sumaMalla,sum_sub_distrib,sum_div]
    rw [sum_comm (s:=s) (t:=range (p+1))]

theorem reduccionPerfil : LeyReduccionPerfil := by
  intro motor ℓ u hr ht h
  have hm : Mallas u := fun j hj p => piezas (h j hj p)
  obtain ⟨hq,htr⟩ := transferencia ℓ u (reduccion motor ℓ u hr ht hm)
  obtain ⟨A,_,dev,_⟩ := existenciaLocal _ _ htr hm
  exact ⟨hq, serieZ _ (Diagonal A) dev⟩

end ReinasTaylor
