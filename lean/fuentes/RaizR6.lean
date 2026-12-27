import RaizR6D

/-! Raíz, paso y orden: las tres leyes, con su tipo exacto.
`RaizR6A`: involuciones, invariancia por permutación y `LeyPaso`. `RaizR6B`: valor en un producto de vértices,
traslado y corte por la raíz. `RaizR6C`: `LeyRaiz`. `RaizR6D`: `LeyOrden`. -/

theorem FilasR6.Raiz.entrega : FilasR6.LeyRaiz ∧ FilasR6.LeyPaso ∧ FilasR6.LeyOrden :=
  ⟨leyRaiz,leyPaso,leyOrden⟩

#check @FilasR6.Raiz.leyPaso
#check @FilasR6.Raiz.leyRaiz
#check @FilasR6.Raiz.leyOrden
#print axioms FilasR6.Raiz.leyPaso
#print axioms FilasR6.Raiz.leyRaiz
#print axioms FilasR6.Raiz.leyOrden
#print axioms FilasR6.Raiz.entrega
